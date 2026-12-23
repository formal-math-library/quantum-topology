import Canon.Other.Proofs.Lemmas.Category.Center.Induction.LoopsRecover
import Canon.Other.Proofs.Lemmas.Category.Karoubi.MatEquivalence

/-!
# A category of loops is completed to the centre

Let a linear category have the families of loop components as its morphisms, composed by fusion.
Sending an object to the induced object of the object it stands for is a fully faithful linear
functor into the centre, and when every object of `C` is stood for and the dimension of `C` is
nonzero, the completion of the category under finite sums and idempotents is the centre.

## Main statements

* `Canon.DrinfeldCenter.exists_equivalence_of_loops`: the equivalence with the centre.
-/

open CategoryTheory CategoryTheory.Idempotents MonoidalCategory Limits

noncomputable section

namespace Canon.DrinfeldCenter

universe w v u

variable {k : Type*} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategory C] {ι : Type w} [Fintype ι] {s : ι → C} (h : IsSplittingFamily k s) {u : ι}
  (e : s u ≅ 𝟙_ C) (δ : ι → k) (h1 : 𝟙 (𝟙_ C) ≠ 0)
  (hδ : ∀ i, rightQuantumTrace (PivotalCategory.pivotalIso (s i)).inv = δ i • 𝟙 (𝟙_ C))
  (hδ0 : ∀ i, δ i ≠ 0)
  (hu : δ u • leftQuantumTrace (PivotalCategory.pivotalIso (s u)).hom = 𝟙 (𝟙_ C))

/-- Induced objects are corepresented by loop components. -/
def loopsHomEquiv {V W : C} {Y Y' : DrinfeldCenter C} {i : V ⟶ Y.1} {p : Y.1 ⟶ V}
    {i' : W ⟶ Y'.1} {p' : Y'.1 ⟶ W}
    (H : IsInduced h e (fun l => PivotalCategory.pivotalIso (s l)) δ V Y i p)
    (H' : IsInduced h e (fun l => PivotalCategory.pivotalIso (s l)) δ W Y' i' p') :
    Loops s V W ≃ₗ[k] (Y ⟶ Y') :=
  (H'.loopsEquiv hδ hδ0 V).trans (H.homEquiv h1 hδ hu Y').symm

/-- On the embedded object the morphism given by loops closes the loops. -/
theorem incl_comp_loopsHomEquiv {V W : C} {Y Y' : DrinfeldCenter C} {i : V ⟶ Y.1} {p : Y.1 ⟶ V}
    {i' : W ⟶ Y'.1} {p' : Y'.1 ⟶ W}
    (H : IsInduced h e (fun l => PivotalCategory.pivotalIso (s l)) δ V Y i p)
    (H' : IsInduced h e (fun l => PivotalCategory.pivotalIso (s l)) δ W Y' i' p')
    (G : Loops s V W) :
    i ≫ (loopsHomEquiv h e δ h1 hδ hδ0 hu H H' G).f = loopsAct Y' G i' :=
  (H.homEquiv h1 hδ hu Y').apply_symm_apply _

/-- Fused loops give the composite morphism. -/
theorem loopsHomEquiv_comp {V W X : C} {Y Y' Y'' : DrinfeldCenter C} {i : V ⟶ Y.1} {p : Y.1 ⟶ V}
    {i' : W ⟶ Y'.1} {p' : Y'.1 ⟶ W} {i'' : X ⟶ Y''.1} {p'' : Y''.1 ⟶ X}
    (H : IsInduced h e (fun l => PivotalCategory.pivotalIso (s l)) δ V Y i p)
    (H' : IsInduced h e (fun l => PivotalCategory.pivotalIso (s l)) δ W Y' i' p')
    (H'' : IsInduced h e (fun l => PivotalCategory.pivotalIso (s l)) δ X Y'' i'' p'')
    (G : Loops s V W) (G' : Loops s W X) :
    loopsHomEquiv h e δ h1 hδ hδ0 hu H H'' (loopsComp h G G') =
      loopsHomEquiv h e δ h1 hδ hδ0 hu H H' G ≫ loopsHomEquiv h e δ h1 hδ hδ0 hu H' H'' G' := by
  refine (H.homEquiv h1 hδ hu Y'').injective ?_
  show i ≫ _ = i ≫ _
  rw [comp_f, incl_comp_loopsHomEquiv, ← Category.assoc, incl_comp_loopsHomEquiv,
    loopsAct_comp, ← incl_comp_loopsHomEquiv h e δ h1 hδ hδ0 hu H' H'', loopsAct_comp_hom]

variable {D : Type*} [Category* D] [Preadditive D] [Linear k D] {P : D → C}
  {Y : D → DrinfeldCenter C} {i : ∀ V, P V ⟶ (Y V).1} {p : ∀ V, (Y V).1 ⟶ P V}
  (H : ∀ V, IsInduced h e (fun l => PivotalCategory.pivotalIso (s l)) δ (P V) (Y V) (i V) (p V))
  (θ : ∀ V W : D, (V ⟶ W) ≃ₗ[k] Loops s (P V) (P W))
  (hθ : ∀ (U V W : D) (f : U ⟶ V) (g : V ⟶ W),
    θ U W (f ≫ g) = loopsComp h (θ U V f) (θ V W g))

/-- The functor to the induced objects, from a category whose morphisms are loop components. -/
def loopsFunctor : D ⥤ DrinfeldCenter C where
  obj := Y
  map {V W} f := loopsHomEquiv h e δ h1 hδ hδ0 hu (H V) (H W) (θ V W f)
  map_id V := by
    obtain ⟨a, ha⟩ := ((θ V V).trans (loopsHomEquiv h e δ h1 hδ hδ0 hu (H V) (H V))).surjective
      (𝟙 (Y V))
    have hm : loopsHomEquiv h e δ h1 hδ hδ0 hu (H V) (H V) (θ V V (𝟙 V ≫ a)) = 𝟙 (Y V) := by
      rw [Category.id_comp]; exact ha
    rw [hθ, loopsHomEquiv_comp] at hm
    rw [show loopsHomEquiv h e δ h1 hδ hδ0 hu (H V) (H V) (θ V V a) = 𝟙 (Y V) from ha,
      Category.comp_id] at hm
    exact hm
  map_comp f g := by rw [hθ, loopsHomEquiv_comp]

/-- The functor to the induced objects is additive. -/
instance loopsFunctor_additive : (loopsFunctor h e δ h1 hδ hδ0 hu H θ hθ).Additive where
  map_add {V W f g} :=
    ((θ V W).trans (loopsHomEquiv h e δ h1 hδ hδ0 hu (H V) (H W))).map_add f g

/-- The functor to the induced objects is linear. -/
instance loopsFunctor_linear : (loopsFunctor h e δ h1 hδ hδ0 hu H θ hθ).Linear k where
  map_smul {V W} f r :=
    ((θ V W).trans (loopsHomEquiv h e δ h1 hδ hδ0 hu (H V) (H W))).map_smul r f

/-- The functor to the induced objects is full. -/
instance loopsFunctor_full : (loopsFunctor h e δ h1 hδ hδ0 hu H θ hθ).Full where
  map_surjective {V W} :=
    ((θ V W).trans (loopsHomEquiv h e δ h1 hδ hδ0 hu (H V) (H W))).surjective

/-- The functor to the induced objects is faithful. -/
instance loopsFunctor_faithful : (loopsFunctor h e δ h1 hδ hδ0 hu H θ hθ).Faithful where
  map_injective {V W} :=
    ((θ V W).trans (loopsHomEquiv h e δ h1 hδ hδ0 hu (H V) (H W))).injective

include h h1 hδ hu in
/-- A central object is a retract of the object induced from its underlying object. -/
theorem nonempty_retract_of_isInduced (e' : ι → k)
    (he : ∀ l, leftQuantumTrace (PivotalCategory.pivotalIso (s l)).hom = e' l • 𝟙 (𝟙_ C))
    (hD : ∑ l, δ l * e' l ≠ 0) (Z : DrinfeldCenter C) {X : C} (a : X ≅ Z.1)
    {W : DrinfeldCenter C} {ι₀ : X ⟶ W.1} {π₀ : W.1 ⟶ X}
    (HW : IsInduced h e (fun l => PivotalCategory.pivotalIso (s l)) δ X W ι₀ π₀) :
    Nonempty (Retract Z W) := by
  let q : W ⟶ Z := (HW.homEquiv h1 hδ hu Z).symm a.hom
  have hq : (a.inv ≫ ι₀) ≫ q.f = 𝟙 Z.1 := by
    rw [Category.assoc, show ι₀ ≫ q.f = a.hom from
      (HW.homEquiv h1 hδ hu Z).apply_symm_apply _, a.inv_hom_id]
  refine ⟨⟨(∑ l, δ l * e' l)⁻¹ • averageHom h h1 hδ (a.inv ≫ ι₀), q, hom_ext ?_⟩⟩
  change ((∑ l, δ l * e' l)⁻¹ •
    average s (fun l => PivotalCategory.pivotalIso (s l)) δ (a.inv ≫ ι₀)) ≫ q.f = 𝟙 Z.1
  have hc := average_comp s (fun l => PivotalCategory.pivotalIso (s l)) δ (𝟙 Z) (a.inv ≫ ι₀) q
  simp only [id_f, Category.id_comp] at hc
  rw [Linear.smul_comp, ← hc, hq, ← id_f, average_hom s _ δ e' he, smul_smul,
    inv_mul_cancel₀ hD, one_smul]

attribute [local instance] karoubiLinear Mat_.linear

include H hθ in
/-- A category of loops in which every object of `C` is stood for is completed to the centre, by
an equivalence that extends the functor to the induced objects. -/
theorem exists_equivalence_of_loops [HasFiniteBiproducts (DrinfeldCenter C)]
    [IsIdempotentComplete (DrinfeldCenter C)] (e' : ι → k)
    (he : ∀ l, leftQuantumTrace (PivotalCategory.pivotalIso (s l)).hom = e' l • 𝟙 (𝟙_ C))
    (hD : ∑ l, δ l * e' l ≠ 0) (hP : ∀ X : C, ∃ V, Nonempty (P V ≅ X)) :
    ∃ E : Karoubi (Mat_ D) ≌ DrinfeldCenter C, (E.functor.Additive ∧ E.functor.Linear k) ∧
      Nonempty ((Mat_.embedding D ⋙ toKaroubi _) ⋙ E.functor ≅
        loopsFunctor h e δ h1 hδ hδ0 hu H θ hθ) :=
  exists_karoubiMat_equivalence _ k fun Z => by
    obtain ⟨V, ⟨a⟩⟩ := hP Z.1
    obtain ⟨ρ⟩ := nonempty_retract_of_isInduced h e δ h1 hδ hu e' he hD Z a (H V)
    exact ⟨(Mat_.embedding D).obj V, ⟨ρ.i ≫ biproduct.ι (fun _ : PUnit => Y V) PUnit.unit,
      biproduct.π (fun _ : PUnit => Y V) PUnit.unit ≫ ρ.r,
      (Category.assoc _ _ _).trans ((congrArg (ρ.i ≫ ·)
        (biproduct.ι_π_self_assoc (fun _ : PUnit => Y V) PUnit.unit _)).trans ρ.retract)⟩⟩

end Canon.DrinfeldCenter
