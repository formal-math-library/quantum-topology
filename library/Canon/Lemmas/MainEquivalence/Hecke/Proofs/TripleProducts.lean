import Canon.Lemmas.MainEquivalence.Commutators.Proofs.OrderedTriples
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.OrderedJoins
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.SheafJoins

/-!
# Products of three sheaves

Let objects over colours with labels be read as tuples of sheaves.  Then three sheaves can be joined
in their order, where either the first two or the last two are joined first.

## Main results

* `SatakeTheory.CoarseFunctor.SheafReading.joinsInOrder`: the products of three sheaves agree.
-/

universe u

open CategoryTheory Opposite MonoidalCategory AlgebraicGeometry DerivedGeometry LanglandsStatement
  SatakeTheory.CoarseFunctor InfinityCat InfinityCat.Operators LanglandsSpectral.RankOne
  DerivedGeometry.Prestack
open CategoryTheory.Functor.LaxMonoidal (μ)
open LanglandsTheory.RanTuples (Labels)
open SatakeTheory.CoarseFunctor.SheafReading (sheafRelabel)

noncomputable section

namespace SatakeTheory.MainEquivalence

open NewLabels FactorisationOperad

/-- Three factors, for a functor that is isomorphic to the identity. -/
private theorem whiskerRight_comp_eq {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C]
    [MonoidalCategory D] [BraidedCategory D] {G : D ⥤ C} [G.LaxMonoidal] {S : C ⥤ C}
    {ι : ∀ x, S.obj x ⟶ x} (hι : ∀ {x y} (f : x ⟶ y), S.map f ≫ ι y = ι x ≫ f) {a v a' a₁ v₁ : D}
    {b b₁ d : C} {e₁ : a ⊗ v ⟶ a'} {e₂ : b ⊗ G.obj v ⟶ b₁} {e₃ : b₁ ⊗ G.obj a ⟶ d}
    {e₄ : b ⊗ G.obj a' ⟶ d}
    (h : e₂ ▷ G.obj a ≫ e₃ = (α_ _ _ _).hom ≫ b ◁ (μ G v a ≫ G.map ((β_ v a).hom ≫ e₁)) ≫ e₄)
    {t : S.obj b ⊗ G.obj v ⟶ S.obj (S.obj b ⊗ G.obj v)} (ht : t ≫ ι _ = 𝟙 _)
    {t' : G.obj v ⊗ G.obj a ⟶ G.obj (v₁ ⊗ a₁)} {j : v₁ ⟶ v} {i : a₁ ⟶ a}
    (ht' : t' ≫ G.map (j ⊗ₘ i) = μ G v a) :
    (t ≫ S.map ((ι b ⊗ₘ 𝟙 (G.obj v)) ≫ e₂)) ▷ G.obj a ≫ (ι b₁ ⊗ₘ 𝟙 (G.obj a)) ≫ e₃ =
      (α_ _ _ _).hom ≫ S.obj b ◁ (t' ≫ G.map ((j ⊗ₘ i) ≫ (β_ v a).hom ≫ e₁)) ≫
        (ι b ⊗ₘ 𝟙 (G.obj a')) ≫ e₄ := by
  have h₂ : t' ≫ G.map ((j ⊗ₘ i) ≫ (β_ v a).hom ≫ e₁) = μ G v a ≫ G.map ((β_ v a).hom ≫ e₁) := by
    rw [G.map_comp, reassoc_of% ht']
  rw [h₂, tensorHom_id, tensorHom_id, tensorHom_id, ← comp_whiskerRight_assoc, Category.assoc, hι,
    reassoc_of% ht, comp_whiskerRight_assoc, h, associator_naturality_left_assoc,
    whisker_exchange_assoc]

private theorem comp_comp_map {C D : Type*} [Category* C] [Category* D] {G : C ⥤ D} {x x₁ y : D}
    {a b c d : C} {p : x ⟶ x₁} {t : x₁ ⟶ y} {s : x ⟶ y} (h : p ≫ t = s) (j : y ⟶ G.obj a)
    (f : a ⟶ b) (f' : b ⟶ c) (g : c ⟶ d) :
    p ≫ (t ≫ j ≫ G.map (f ≫ f')) ≫ G.map g = s ≫ j ≫ G.map (f ≫ f' ≫ g) := by
  subst h
  simp

/-- The marked labels among all are a map of labels. -/
theorem graphSpread_eq {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k))) (W : Prestack k)
    {r : ℕ} (Q : NewLabels.{u + 1} (r + 1)) : graphSpread X W Q =
      spreadDiagonal X W fun i : Labels.{u} r => (⟨Q.label i.down⟩ : Labels.{u} Q.card) :=
  (spreadDiagonal_comp X W _ _).symm.trans (congrArg (spreadDiagonal X W)
    (funext fun i => congrArg ULift.up (label_joinMarks_leftLabel Q i.down)))

variable {k : Type u} [Field k] [CharZero k] [SSet.Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {X : Over (Spec (CommRingCat.of k))}
  {W : Prestack k} {F : TensorPullback (ColoursQCoh hm)} (hF : F = colourPullbacks hm) {r : ℕ}

include hF in
private theorem relabelTensor_comp_eq {n : ℕ} {ω : Fin (r + 1) → Fin (n + 1)}
    {g : spreadPrestack X W (Labels.{u} n) ⟶ spreadPrestack X W (Labels.{u} r)}
    (hg : g = spreadDiagonal X W fun i => ⟨ω i.down⟩)
    {A V A₁ : ColoursQCoh hm (spreadPrestack X W (Labels.{u} r))}
    {B B₁ D : ColoursQCoh hm (spreadPrestack X W (Labels.{u} n))} {e₁ : A ⊗ V ⟶ A₁}
    {e₂ : B ⊗ (F.map g).obj V ⟶ B₁} {e₃ : B₁ ⊗ (F.map g).obj A ⟶ D}
    {e₄ : B ⊗ (F.map g).obj A₁ ⟶ D} (h : e₂ ▷ (F.map g).obj A ≫ e₃ =
      (α_ _ _ _).hom ≫ B ◁ (μ (F.map g) V A ≫ (F.map g).map ((β_ V A).hom ≫ e₁)) ≫ e₄)
    {pA : (sheafRelabel ω).obj A = (F.map g).obj A} {pV : (sheafRelabel ω).obj V = (F.map g).obj V}
    {pA₁ : (sheafRelabel ω).obj A₁ = (F.map g).obj A₁} :
    ((relabelTensor (χ := id) (ω₁ := ω) (ω₂ := id) (fun _ => rfl) (fun _ => rfl) B V).hom ≫
        (sheafRelabel id).map ((eqToHom (obj_sheafRelabel_id B) ⊗ₘ eqToHom pV) ≫ e₂)) ▷
          (sheafRelabel ω).obj A ≫ (eqToHom (obj_sheafRelabel_id B₁) ⊗ₘ eqToHom pA) ≫ e₃ =
      (α_ _ _ _).hom ≫ (sheafRelabel id).obj B ◁
        ((relabelTensor (φ := id) (ψ := id) (fun _ => rfl) (fun _ => rfl) V A).hom ≫
          (sheafRelabel ω).map ((eqToHom (obj_sheafRelabel_id V) ⊗ₘ
            eqToHom (obj_sheafRelabel_id A)) ≫ (β_ V A).hom ≫ e₁)) ≫
              (eqToHom (obj_sheafRelabel_id B) ⊗ₘ eqToHom pA₁) ≫ e₄ := by
  subst hF hg
  have hι {x y : ColoursQCoh hm (spreadPrestack X W (Labels.{u} n))} (f : x ⟶ y) :
      (sheafRelabel id).map f ≫ eqToHom (obj_sheafRelabel_id y) =
        eqToHom (obj_sheafRelabel_id x) ≫ f := by
    rw [← relabelId_hom_app, ← relabelId_hom_app]
    exact relabelId.hom.naturality f
  refine whiskerRight_comp_eq (G := sheafRelabel ω) (S := sheafRelabel id)
    (ι := fun x => eqToHom (obj_sheafRelabel_id x)) hι h ?_ ?_
  · rw [← relabelId_hom_app]
    exact relabelTensor_relabelId ω id B V
  · rw [← relabelId_hom_app, ← relabelId_hom_app]
    exact relabelTensor_map_relabelId ω V A

variable {𝒳 : Type*} [Category* 𝒳] {P : 𝒳 ⥤ FactorisationOperad.{u + 1}} {𝒞 : ℕ → Type*}
  [∀ n, Category* (𝒞 n)] {O : ∀ n, 𝒞 n ⥤ FinPtd.{u + 1}} (R : SheafReading hm X W P O)

variable {hF} in
/-- **Three sheaves are joined in their order**, either the first two or the last two at first. -/
theorem _root_.SatakeTheory.CoarseFunctor.SheafReading.joinsInOrder (hP : HasTuples P) :
    (R.sheafColours hF).JoinsInOrder := by
  intro r Q A V A₁ B B₁ D e₁ e₂ e₃ e₄ h T a v b ha hv hb T₁ a₁ v₁ ha₁ hv₁ p₁ h₁ h₁' T₂ v₂ b₂ hv₂ hb₂
    p₂ h₂ h₂' T₃ a₃ b₃ ha₃ hb₃ p₃ h₃ h₃' T₄ a₄ b₄ ha₄ hb₄ p₄ h₄ h₄'
  let E : SheafTriple R (r := r) (s := r) (t := Q.card) A V B := ⟨T, a, v, b, ha, hv, hb⟩
  have k₀ : AreJointlySurjective (id : Fin (r + 1) → Fin (r + 1)) id := fun j => .inl ⟨j, rfl⟩
  have k₁ : AreJointlySurjective Q.label id := fun j => .inr ⟨j, rfl⟩
  obtain ⟨K⟩ := SheafTriple.nonempty_firstJoin (h := k₀) hP E
  obtain ⟨L⟩ := SheafTriple.nonempty_lastJoin (h := k₁) hP E
  obtain ⟨K'⟩ := SheafPair.nonempty R hP (r := r) (s := Q.card) A₁ B
  obtain ⟨L'⟩ := SheafPair.nonempty R hP (r := r) (s := Q.card) A B₁
  obtain ⟨t₁, f₁, s₁, j₁⟩ := exists_inTurn_eq hF hP ha₁ hv₁ K.pair
  obtain ⟨t₂, f₂, s₂, j₂⟩ := exists_graphColour_eq hF hv₂ hb₂ hP L.pair
  obtain ⟨t₃, f₃, s₃, j₃⟩ := exists_graphColour_eq hF ha₃ hb₃ hP L'
  obtain ⟨t₄, f₄, s₄, j₄⟩ := exists_graphColour_eq hF ha₄ hb₄ hP K'
  have q₁ : p₁ ≫ t₁ = K.select := K.pair.hom_ext hP
    ((Category.assoc _ _ _).trans ((congrArg (p₁ ≫ ·) f₁).trans (h₁.trans K.select_fst.symm)))
    ((Category.assoc _ _ _).trans ((congrArg (p₁ ≫ ·) s₁).trans (h₁'.trans K.select_snd.symm)))
  have q₂ : p₂ ≫ t₂ = L.select := L.pair.hom_ext hP
    ((Category.assoc _ _ _).trans ((congrArg (p₂ ≫ ·) f₂).trans (h₂.trans L.select_fst.symm)))
    ((Category.assoc _ _ _).trans ((congrArg (p₂ ≫ ·) s₂).trans (h₂'.trans L.select_snd.symm)))
  have hg := graphSpread_eq X W Q
  have pG (A : ColoursQCoh hm (spreadPrestack X W (Labels.{u} r))) :
      (sheafRelabel Q.label).obj A = (F.map (graphSpread X W Q)).obj A := by
    subst hF
    exact congrArg (fun f => (pullbackColourMap hm f).obj A) hg.symm
  have H := relabelTensor_comp_eq hF (n := Q.card) hg h (pA := pG A) (pV := pG V) (pA₁ := pG A₁)
  have h₅ : (p₄ ≫ t₄) ≫ K'.fst = K.select ≫ (K.pair.join k₀ (Equiv.refl _)).total ≫
      (R.colour r).map ((eqToHom (obj_sheafRelabel_id V) ⊗ₘ eqToHom (obj_sheafRelabel_id A)) ≫
        (β_ V A).hom ≫ e₁.hom) :=
    (Category.assoc _ _ _).trans ((congrArg (p₄ ≫ ·) f₄).trans (h₄.trans ((congrArg
      (p₁ ≫ · ≫ (R.colour r).map e₁.hom) (j₁ k₀)).trans (comp_comp_map q₁ _ _ _ _))))
  have h₆ : (p₃ ≫ t₃) ≫ L'.snd = L.select ≫ (L.pair.join k₁ (Equiv.refl _)).total ≫
      (R.colour Q.card).map ((eqToHom (obj_sheafRelabel_id B) ⊗ₘ eqToHom (pG V)) ≫ e₂.hom) :=
    (Category.assoc _ _ _).trans ((congrArg (p₃ ≫ ·) s₃).trans (h₃'.trans ((congrArg (p₂ ≫ ·)
      (j₂ e₂ k₁)).trans ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) q₂)))))
  have key := K.comp_join_eq (χ₁ := Q.label) (χ₃ := id) (ω₁ := Q.label) (ω₂ := Q.label)
    (ω₃ := id) hP L (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) k₁ k₁ H h₅
    ((Category.assoc _ _ _).trans ((congrArg (p₄ ≫ ·) s₄).trans h₄'))
    ((Category.assoc _ _ _).trans ((congrArg (p₃ ≫ ·) f₃).trans h₃)) h₆
  exact (congrArg (p₃ ≫ ·) (j₃ e₃ k₁)).trans ((Category.assoc _ _ _).symm.trans (key.trans
    ((Category.assoc _ _ _).trans (congrArg (p₄ ≫ ·) (j₄ e₄ k₁).symm))))

end SatakeTheory.MainEquivalence
