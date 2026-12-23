import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.FormPairing
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.Proofs.ProductForms
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Convolution.Proofs.SheafPullback

/-!
# Forms are linear functions of sections

Let `S` be an affine prestack and let the restriction to `V` of a sheaf be induced from an affine
chart.  Then the forms on the tensor product of a bundle on `S × V` with it are the linear functions
of the sections of the bundle over the chart.

## Main results

* `SatakeTheory.CoarseFunctor.isUniversalArrowTo_restrictVector`: the vector from which the sheaf is
  induced gives universal maps of bundles over the chart.
* `SatakeTheory.CoarseFunctor.existsUnique_formPairing`: forms are linear functions of sections.
-/

universe v₁ v₂ u₁ u₂ u

open CategoryTheory MonoidalCategory Simplicial SSet DerivedGeometry DerivedGeometry.Prestack
  InfinityCat LanglandsSpectral.RankOne SatakeTheory.Tori
open Functor.LaxMonoidal Functor.OplaxMonoidal

noncomputable section

namespace SatakeTheory.CoarseFunctor

section

variable {C : Type*} [Category* C] [Preadditive C] [MonoidalCategory C] {K : C} {n : ℕ}
  {ψ : Fin n → (K ⟶ 𝟙_ C)} {s : Fin n → (𝟙_ C ⟶ K)}

/-- Functions on an object with a dual basis are the linear functions of its vectors. -/
theorem existsUnique_comp_eq_of_dualBasis (h : 𝟙 K = ∑ j, ψ j ≫ s j) {l : (𝟙_ C ⟶ K) → End (𝟙_ C)}
    (hl : ∀ u u', l (u + u') = l u + l u') (hl' : ∀ κ u, l (κ ≫ u) = κ ≫ l u) :
    ∃! f : K ⟶ 𝟙_ C, ∀ u, u ≫ f = l u := by
  refine ⟨∑ j, ψ j ≫ l (s j), fun u => ?_, fun f hf => ?_⟩
  · have h₁ := map_sum (AddMonoidHom.mk' l hl) (fun j => (u ≫ ψ j) ≫ s j) Finset.univ
    simp only [AddMonoidHom.mk'_apply, hl'] at h₁
    simp only [Category.assoc, ← Preadditive.comp_sum, ← h, Category.comp_id] at h₁
    rw [h₁, Preadditive.comp_sum]
  · rw [← Category.id_comp f, h, Preadditive.sum_comp]
    exact Finset.sum_congr rfl fun j _ => by rw [Category.assoc, hf]

end

section

variable {C D : Type*} [Category* C] [MonoidalCategory C] [Category* D] [MonoidalCategory D]
  {G : C ⥤ D}

/-- Multiplication with a vector is a map of objects. -/
theorem vectorMul_eq_comp [G.LaxMonoidal] {A B : C} (a : 𝟙_ D ⟶ G.obj A) (b : 𝟙_ D ⟶ G.obj B) :
    vectorMul G a b = a ≫ (ρ_ (G.obj A)).inv ≫ G.obj A ◁ b ≫ μ G A B := by
  rw [vectorMul, MonoidalCategory.tensorHom_def, unitors_inv_equal, Category.assoc,
    ← rightUnitor_inv_naturality_assoc]

/-- If multiplication with a vector from one side is universal, then so is that from the other. -/
theorem isUniversalArrowTo_whiskerLeft_of_whiskerRight [BraidedCategory C] [BraidedCategory D]
    [G.Braided] {A B B' : C} {U : D} {x : U ⟶ G.obj B}
    (h : G.IsUniversalArrowTo (x ▷ G.obj A ≫ μ G B A)) (v : 𝟙_ D ≅ U) (f : B ≅ B')
    {b : 𝟙_ D ⟶ G.obj B'} (hb : v.hom ≫ x ≫ G.map f.hom = b) :
    G.IsUniversalArrowTo ((ρ_ (G.obj A)).inv ≫ G.obj A ◁ b ≫ μ G A B') := by
  have h₁ : (ρ_ (G.obj A)).inv ≫ G.obj A ◁ b ≫ μ G A B' = ((λ_ (G.obj A)).inv ≫ v.hom ▷ G.obj A) ≫
      (x ▷ G.obj A ≫ μ G B A) ≫ G.map ((β_ B A).hom ≫ A ◁ f.hom) := by
    rw [← hb, G.map_comp, Category.assoc, Category.assoc, Functor.LaxBraided.braided_assoc]
    simp
  rw [h₁, Functor.IsUniversalArrowTo.precomp_iff, Functor.IsUniversalArrowTo.postcomp_iff]
  exact h

end

section

variable {𝒮 : Type u₁} [Category.{v₁} 𝒮] {𝒜 : 𝒮 → Type u₂} [∀ A, Category.{v₂} (𝒜 A)]
  [∀ A, MonoidalCategory (𝒜 A)] [∀ A, SymmetricCategory (𝒜 A)] {F : TensorPullback 𝒜}
  {T Z B B' : 𝒮} {O : 𝒜 B} {D : 𝒜 B'} {c : T ⟶ Z} {m : Z ⟶ B} {n : Z ⟶ B'} {m₁ : T ⟶ B}
  {n₁ : T ⟶ B'} (w : c ≫ m = m₁) (w' : c ≫ n = n₁)

/-- If multiplication with a vector is universal, then the pairings with this vector are the
functions of the other vector. -/
theorem existsUnique_formPairing_of_isUniversalArrowTo {b : 𝟙_ (𝒜 T) ⟶ (F.map n₁).obj D}
    (hb : (F.map c).IsUniversalArrowTo ((ρ_ _).inv ≫ (F.map c).obj ((F.map m).obj O) ◁
      (b ≫ (F.comp w').inv.app D) ≫ μ (F.map c) _ ((F.map n).obj D)))
    {l : (𝟙_ (𝒜 T) ⟶ (F.map m₁).obj O) → End (𝟙_ (𝒜 T))}
    (hl : ∃! f : (F.map m₁).obj O ⟶ 𝟙_ (𝒜 T), ∀ u, u ≫ f = l u) :
    ∃! g : (F.map m).obj O ⊗ (F.map n).obj D ⟶ 𝟙_ (𝒜 Z), ∀ u, formPairing F w w' g u b = l u := by
  set θ := (ρ_ _).inv ≫ (F.map c).obj ((F.map m).obj O) ◁ (b ≫ (F.comp w').inv.app D) ≫
    μ (F.map c) _ ((F.map n).obj D)
  have hp (g : (F.map m).obj O ⊗ (F.map n).obj D ⟶ 𝟙_ (𝒜 Z)) (u) : formPairing F w w' g u b =
      u ≫ (F.comp w).inv.app O ≫ (θ ≫ (F.map c).map g) ≫ η (F.map c) := by
    rw [formPairing, vectorMul_eq_comp]
    simp only [Category.assoc, θ]
  obtain ⟨f, hf, hf'⟩ := hl
  obtain ⟨g, hg : θ ≫ (F.map c).map g = _⟩ := (hb _).2 ((F.comp w).hom.app O ≫ f ≫ ε (F.map c))
  refine ⟨g, fun u => ?_, fun g' hg' => (hb _).1 (Eq.trans ?_ hg.symm)⟩
  · rw [hp, hg, Category.assoc, Category.assoc, Functor.Monoidal.ε_η, Category.comp_id,
      Iso.inv_hom_id_app_assoc]
    exact hf u
  · rw [← hf' _ fun u => (hp g' u).symm.trans (hg' u)]
    simp

/-- Pullbacks of vectors in a commutative square. -/
theorem restrictVector_square {Y V W : 𝒮} {P : 𝒜 W} {s : T ⟶ Y} {d : Y ⟶ V} {p : Z ⟶ V} {q : V ⟶ W}
    (h : c ≫ p = s ≫ d) (h' : c ≫ p ≫ q = s ≫ d ≫ q) (a : 𝟙_ (𝒜 Y) ⟶ (F.map (d ≫ q)).obj P) :
    ε (F.map s) ≫ ((F.map s).map (a ≫ (F.comp rfl).inv.app P) ≫ (F.comp rfl).hom.app _ ≫
      (F.comp h).inv.app _) ≫ (F.map c).map ((F.comp rfl).hom.app P) =
        restrictVector F rfl a ≫ (F.comp h').inv.app P := by
  have h₁ := F.comp_assoc rfl rfl rfl (Category.assoc s d q) P
  have h₂ := F.comp_assoc h rfl h' (Category.assoc s d q) P
  rw [← cancel_mono ((F.comp h').hom.app P)]
  simp only [Category.assoc, Iso.inv_hom_id_app, Category.comp_id, h₂, Functor.map_comp,
    restrictVector]
  rw [Iso.inv_hom_id_app_assoc, ← h₁, ← (F.map s).map_comp_assoc ((F.comp rfl).inv.app P),
    Iso.inv_hom_id_app]
  simp

end

attribute [local instance] preadditiveColours

theorem prodMap_snd_comp {k : Type u} [CommRing k] (S : Prestack k) {V Y W : Prestack k} (d : Y ⟶ V)
    (q : V ⟶ W) : prod.map (𝟙 S) d ≫ prod.snd S V ≫ q = prod.snd S Y ≫ d ≫ q := by
  rw [← Category.assoc, prod.map_snd, Category.assoc]

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {S V Y W B : Prestack k}
  {w : (dgPoints S : SSet.{u + 1}) _⦋0⦌} {y : (dgPoints Y : SSet.{u + 1}) _⦋0⦌}

/-- A vector on a chart from which a sheaf is induced gives maps from bundles over the chart that
are universal. -/
theorem isUniversalArrowTo_restrictVector {d : Y ⟶ V} (hd : IsUniversallyLeftAdjointable d)
    (hd' : leftFibrations (Hom.points d)) {q : V ⟶ W}
    {P : ColoursQCoh hm W} {a : 𝟙_ _ ⟶ (pullbackColourMap hm (d ≫ q)).obj P}
    (ha : (pullbackColourMap hm d).IsUniversalArrowTo
      (a ≫ (pullbackColourMapComp hm d q).inv.app P)) (E : ColoursQCoh hm (prod S V)) :
    (pullbackColourMap hm (prod.map (𝟙 S) d)).IsUniversalArrowTo ((ρ_ _).inv ≫
      (pullbackColourMap hm (prod.map (𝟙 S) d)).obj E ◁
        (restrictVector (colourPullbacks hm) rfl a ≫
          ((colourPullbacks hm).comp (prodMap_snd_comp S d q)).inv.app P) ≫
            μ (pullbackColourMap hm (prod.map (𝟙 S) d)) E
              ((pullbackColourMap hm (prod.snd S V ≫ q)).obj P)) := by
  have := innerFibration_moduleFamilyProj k
  have := quasicategory_moduleFamily k
  let F := colourPullbacks hm
  let c := prod.map (𝟙 S) d
  have w₀ : c ≫ prod.snd S V = prod.snd S Y ≫ d := prod.map_snd _ _
  have hF : (pullbackColourMapComp hm d q).inv.app P = (F.comp (rfl : d ≫ q = _)).inv.app P := by
    obtain ⟨h₁, e₁⟩ := exists_pullbackColourMapComp_app hm d q P
    obtain ⟨h₂, e₂⟩ := isStrict_colourPullbacks hm (rfl : d ≫ q = _) P
    have h : (pullbackColourMapComp hm d q).app P = (F.comp (rfl : d ≫ q = _)).app P :=
      Iso.ext (e₁.trans e₂.symm)
    exact congrArg Iso.inv h
  rw [hF] at ha
  have hu := isUniversalArrowTo_pullback_tensor hd hd' (isPullback_prodMap_id S d).flip
    (e := F.comp rfl ≪≫ (F.comp w₀).symm) ((isStrict_colourPullbacks hm).exists_square w₀) ha E
  exact isUniversalArrowTo_whiskerLeft_of_whiskerRight hu
    (Functor.Monoidal.εIso (pullbackColourMap hm (prod.snd S Y))) ((F.comp rfl).app P)
      (restrictVector_square (F := F) (P := P) w₀ (prodMap_snd_comp S d q) a)

/-- **Forms are linear functions of sections** over a chart from which the second factor is
induced. -/
theorem existsUnique_formPairing (hw : IsStronglyInitial w) (hy : IsStronglyInitial y) {d : Y ⟶ V}
    (hd : IsUniversallyLeftAdjointable d) (hd' : leftFibrations (Hom.points d)) {q : V ⟶ W}
    {P : ColoursQCoh hm W} {a : 𝟙_ _ ⟶ (pullbackColourMap hm (d ≫ q)).obj P}
    (ha : (pullbackColourMap hm d).IsUniversalArrowTo
      (a ≫ (pullbackColourMapComp hm d q).inv.app P)) {O O' : ColoursQCoh hm B} [ExactPairing O O']
    (hO : toSkeleton O ∈ connectiveClasses B) (hO' : toSkeleton O' ∈ connectiveClasses B)
    {m : prod S V ⟶ B} {m₁ : prod S Y ⟶ B} (hm₁ : prod.map (𝟙 S) d ≫ m = m₁)
    {l : (𝟙_ _ ⟶ (pullbackColourMap hm m₁).obj O) → End (𝟙_ (ColoursQCoh hm (prod S Y)))}
    (hl : ∀ u u', l (u + u') = l u + l u') (hl' : ∀ κ u, l (κ ≫ u) = κ ≫ l u) :
    ∃! g : (pullbackColourMap hm m).obj O ⊗ (pullbackColourMap hm (prod.snd S V ≫ q)).obj P ⟶ 𝟙_ _,
      ∀ u, formPairing (colourPullbacks hm) hm₁ (prodMap_snd_comp S d q) g u
        (restrictVector (colourPullbacks hm) rfl a) = l u := by
  obtain ⟨z, hz⟩ := exists_isStronglyInitial_prod hw hy
  let _ := Functor.Monoidal.mapExactPairing (pullbackColourMap hm m₁) O O'
  have hc {K : ColoursQCoh hm B} (hK : toSkeleton K ∈ connectiveClasses _) :
      toSkeleton ((pullbackColourMap hm m₁).obj K) ∈ connectiveClasses _ :=
    toSkeleton_pullbackColourMap hm m₁ K ▸ pullbackClass_mem_connectiveClasses m₁ hK
  obtain ⟨n, ψ, s, h⟩ := exists_affineDualBasis hz (hc hO) (hc hO') (Iso.refl _)
  exact existsUnique_formPairing_of_isUniversalArrowTo (F := colourPullbacks hm) (O := O) hm₁ _
    (isUniversalArrowTo_restrictVector hd hd' ha ((pullbackColourMap hm m).obj O))
      (existsUnique_comp_eq_of_dualBasis h hl hl')

end SatakeTheory.CoarseFunctor
