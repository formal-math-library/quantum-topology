import Canon.Lemmas.MainEquivalence.Zeros.DivisorMap
import Canon.Lemmas.MainEquivalence.Zeros.InducedLines
import Canon.Lemmas.SatakeTheory.Tori.Orbit.Modification.Twist

/-!
# The line of a sum of divisors

Two lines are a bundle for the square of the multiplicative group.  The line of a sum of two moving
divisors on a curve is induced from the pair of their lines along the product of units.

## Main definitions and results

* `MainEquivalence.productFun`: the product of sections of two lines.
* `MainEquivalence.divisorPair`: the lines of two moving divisors.
* `MainEquivalence.nonempty_hom_divisorPair_mul`: the line of the sum.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open AlgebraicGeometry.SchemeTorsor ClassicalLanglands LanglandsStatement LanglandsTheory.BunPicard

namespace MainEquivalence

section

open scoped MonObj

variable {k : Type u} [CommRing k] {Y Y' : Over (Spec (CommRingCat.of k))}
  {P Q : SchemeTorsor (lineUnits k) Y} {P' Q' : SchemeTorsor (lineUnits k) Y'}

/-- The ideal of zeros of a product. -/
theorem comap_lineZero_mul_eq (f g : Y ⟶ lineMonoid k) :
    (lineZero k).comap (f * g).left = (lineZero k).comap f.left * (lineZero k).comap g.left := by
  refine Scheme.IdealSheafData.ext (funext fun U => ?_)
  rw [Scheme.IdealSheafData.ideal_mul, Pi.mul_apply, ideal_comap_lineZero, ideal_comap_lineZero,
    ideal_comap_lineZero, coordinateOfMap_mul, map_mul, Ideal.span_singleton_mul_span_singleton]

/-- The product of sections of two lines, as a function on the pairs of frames. -/
def productFun (s : SectionOfLine P) (t : SectionOfLine Q) : (P.prod Q).tot ⟶ lineMonoid k :=
  P.prodFst Q ≫ s.toFun * P.prodSnd Q ≫ t.toFun

/-- It moves by the product of units. -/
theorem act_productFun (s : SectionOfLine P) (t : SectionOfLine Q) :
    ((P.prod Q).act ≫ productFun s t) *
        (snd _ _ ≫ (MonObj.mul : lineUnits k ⊗ lineUnits k ⟶ _) ≫ lineUnitsInclusion k) =
      fst _ _ ≫ productFun s t := by
  have h₁ := s.lift_act_mul (fst _ (lineUnits k ⊗ lineUnits k) ≫ P.prodFst Q) (snd _ _ ≫ fst _ _)
  have h₂ := t.lift_act_mul (fst _ (lineUnits k ⊗ lineUnits k) ≫ P.prodSnd Q) (snd _ _ ≫ snd _ _)
  have h₃ := mul_comp_lineUnitsInclusion
    (snd (P.prod Q).tot (lineUnits k ⊗ lineUnits k) ≫ fst _ _) (snd _ _ ≫ snd _ _)
  rw [← act_prodFst_assoc] at h₁
  rw [← act_prodSnd_assoc] at h₂
  rw [Hom.mul_def, ← comp_lift, lift_fst_snd, Category.comp_id, Category.assoc] at h₃
  rw [h₃, productFun, MonObj.comp_mul, MonObj.comp_mul, ← Category.assoc (fst _ _), ← h₁,
    ← Category.assoc (fst _ _), ← h₂]
  refine coordinateOfMap_injective ?_
  simp only [coordinateOfMap_mul]
  exact mul_mul_mul_comm _ _ _ _

/-- Its zeros are those of the factors. -/
theorem comap_productFun {s : SectionOfLine P} {t : SectionOfLine Q} {I J : Y.left.IdealSheafData}
    (hI : I.comap P.proj.left = (lineZero k).comap s.toFun.left)
    (hJ : J.comap Q.proj.left = (lineZero k).comap t.toFun.left) :
    (I * J).comap (P.prod Q).proj.left = (lineZero k).comap (productFun s t).left := by
  have hI' : I.comap (P.prodFst Q ≫ P.proj).left =
      (lineZero k).comap (P.prodFst Q ≫ s.toFun).left := by
    rw [Over.comp_left, Over.comp_left, Scheme.IdealSheafData.comap_comp, hI,
      Scheme.IdealSheafData.comap_comp]
  have hJ' : J.comap (P.prodSnd Q ≫ Q.proj).left =
      (lineZero k).comap (P.prodSnd Q ≫ t.toFun).left := by
    rw [Over.comp_left, Over.comp_left, Scheme.IdealSheafData.comap_comp, hJ,
      Scheme.IdealSheafData.comap_comp]
  rw [← (P.isPullback_prodFst Q).w] at hJ'
  rw [productFun, comap_lineZero_mul_eq, ← hI', ← hJ', ← Scheme.IdealSheafData.comap_mul, prod_proj]

/-- Maps that respect the sections respect their product. -/
theorem comp_productFun {f : Y' ⟶ Y} {m : MapOver f P' P} {n : MapOver f Q' Q}
    {s : SectionOfLine P} {t : SectionOfLine Q} {s' : SectionOfLine P'} {t' : SectionOfLine Q'}
    (hs : m.hom ≫ s.toFun = s'.toFun) (ht : n.hom ≫ t.toFun = t'.toFun) :
    (prodMapOver m n).hom ≫ productFun s t = productFun s' t' := by
  rw [productFun, MonObj.comp_mul, prodMapOver_hom_fst_assoc, prodMapOver_hom_snd_assoc, hs, ht,
    productFun]

end

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {ι κ κ₁ κ₂ : Type u} [Fintype κ] [Fintype κ₁] [Fintype κ₂]

section

variable {A B C : CommAlgCat.{u} k} {x : κ₁ → ((algSpec (.of k)).obj (op A) ⟶ X)}
  {y : κ₁ → ((algSpec (.of k)).obj (op B) ⟶ X)} {z : κ₁ → ((algSpec (.of k)).obj (op C) ⟶ X)}
  {x' : κ₂ → ((algSpec (.of k)).obj (op A) ⟶ X)} {y' : κ₂ → ((algSpec (.of k)).obj (op B) ⟶ X)}
  {z' : κ₂ → ((algSpec (.of k)).obj (op C) ⟶ X)}

/-- The map from the lines of two divisors to those of their inverse images. -/
def divisorPairHom (f : A ⟶ B) (h : ∀ i, (algSpec (.of k)).map f.op ≫ x i = y i)
    (h' : ∀ i, (algSpec (.of k)).map f.op ≫ x' i = y' i) :
    (⟨A, (divisorLine x).prod (divisorLine x')⟩ : BunPoint X (lineUnits k ⊗ lineUnits k)) ⟶
      ⟨B, (divisorLine y).prod (divisorLine y')⟩ :=
  ⟨f, prodMapOver (divisorHom f h).torsor (divisorHom f h').torsor⟩

theorem divisorPairHom_comp (f : A ⟶ B) (g : B ⟶ C)
    (h : ∀ i, (algSpec (.of k)).map f.op ≫ x i = y i)
    (h' : ∀ i, (algSpec (.of k)).map f.op ≫ x' i = y' i)
    (e : ∀ i, (algSpec (.of k)).map g.op ≫ y i = z i)
    (e' : ∀ i, (algSpec (.of k)).map g.op ≫ y' i = z' i)
    (w : ∀ i, (algSpec (.of k)).map (f ≫ g).op ≫ x i = z i)
    (w' : ∀ i, (algSpec (.of k)).map (f ≫ g).op ≫ x' i = z' i) :
    divisorPairHom (f ≫ g) w w' = divisorPairHom f h h' ≫ divisorPairHom g e e' := by
  have w₀ : X ◁ (algSpec (.of k)).map g.op ≫ X ◁ (algSpec (.of k)).map f.op =
      X ◁ (algSpec (.of k)).map (f ≫ g).op := by simp
  have h₁ : (divisorHom (f ≫ g) w).torsor =
      (divisorHom g e).torsor.compOver (divisorHom f h).torsor w₀ :=
    MapOver.ext (congrArg (fun m => m.torsor.hom) (divisorHom_comp f g h e w))
  have h₂ : (divisorHom (f ≫ g) w').torsor =
      (divisorHom g e').torsor.compOver (divisorHom f h').torsor w₀ :=
    MapOver.ext (congrArg (fun m => m.torsor.hom) (divisorHom_comp f g h' e' w'))
  exact BunPoint.Hom.ext rfl (congrArg MapOver.hom
    ((congrArg₂ prodMapOver h₁ h₂).trans (prodMapOver_compOver _ _ _ _ w₀)))

end

variable (X) (j₁ : κ₁ → ι) (j₂ : κ₂ → ι)

/-- The lines of two divisors, as a functor of their points. -/
def divisorPairFunctor : ((algSpec (.of k)).rightOp ⋙ markedPoints X ι).Elements ⥤
    BunPoint X (lineUnits k ⊗ lineUnits k) where
  obj a := ⟨a.1, (divisorLine fun i => a.2 (j₁ i)).prod (divisorLine fun i => a.2 (j₂ i))⟩
  map m := divisorPairHom m.1 (fun i => congrFun m.2 (j₁ i)) fun i => congrFun m.2 (j₂ i)
  map_id a := by
    have h {κ : Type u} [Fintype κ] (j : κ → ι) :
        (divisorHom (𝟙 a : a ⟶ a).1 fun i => congrFun (𝟙 a : a ⟶ a).2 (j i)).torsor.hom =
          𝟙 (divisorLine fun i => a.2 (j i)).tot :=
      congrArg (fun m => m.torsor.hom)
        ((divisorFunctor X κ).map_id ((pointsStackMap X j).toFunctor.obj a))
    refine BunPoint.Hom.ext rfl (show (prodMapOver _ _).hom = 𝟙 _ from
      (isPullback_prodFst _ _).hom_ext ?_ ?_)
    · exact (prodMapOver_hom_fst _ _).trans ((congrArg (_ ≫ ·) (h j₁)).trans
        ((Category.comp_id _).trans (Category.id_comp _).symm))
    · exact (prodMapOver_hom_snd _ _).trans ((congrArg (_ ≫ ·) (h j₂)).trans
        ((Category.comp_id _).trans (Category.id_comp _).symm))
  map_comp m n := divisorPairHom_comp m.1 n.1 _ _ _ _ (fun i => congrFun (m ≫ n).2 (j₁ i))
    fun i => congrFun (m ≫ n).2 (j₂ i)

/-- **The lines of two divisors**, as a map to bundles for the square of the multiplicative
group. -/
def divisorPair : (pointsStack X ι).toBasedCategory ⥤ᵇ
    (bunStack X (lineUnits k ⊗ lineUnits k)).toBasedCategory where
  toFunctor := divisorPairFunctor X j₁ j₂
  w := rfl

section Flat

variable {G G' Y T : Over (Spec (CommRingCat.of k))} [GrpObj G] [GrpObj G']

omit [IsAlgClosed k] in
theorem flat_prodFst (P : SchemeTorsor G Y) (Q : SchemeTorsor G' Y) : Flat (P.prodFst Q).left :=
  MorphismProperty.of_isPullback ((P.isPullback_prodFst Q).flip.map (Over.forget _)) Q.flat

omit [IsAlgClosed k] in
theorem flat_prodSnd (P : SchemeTorsor G Y) (Q : SchemeTorsor G' Y) : Flat (P.prodSnd Q).left :=
  MorphismProperty.of_isPullback ((P.isPullback_prodFst Q).map (Over.forget _)) P.flat

omit [IsAlgClosed k] in
theorem hasRegularEquations_comap_proj {J : Y.left.IdealSheafData} (hJ : HasRegularEquations J)
    (P : SchemeTorsor G Y) : HasRegularEquations (J.comap P.proj.left) :=
  have := P.flat
  hJ.comap _

variable {X} in
theorem hasRegularEquations_comp_divisorSection {x : κ → (Y ⟶ X)} {l : T ⟶ (divisorLine x).tot}
    (hl : Flat l.left) :
    HasRegularEquations ((lineZero k).comap (l ≫ (divisorSection x).toFun).left) :=
  SectionOfLine.hasRegularEquations_comap_toFun (hasRegularEquations_graphsIdeal_family x)
    (hasZeros_divisorSection x) l

end Flat

omit [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom] in
theorem comp_whiskerLeft_eqToHom {A : CommAlgCat.{u} k} {T : Over (Spec (CommRingCat.of k))}
    (f : T ⟶ X ⊗ (algSpec (.of k)).obj (op A)) (h : A = A) :
    f = f ≫ X ◁ (algSpec (.of k)).map (eqToHom h).op := by
  simp

variable [IsAffineHom (lineUnits k).hom] [Flat (lineUnits k).hom]
  [LocallyOfFinitePresentation (lineUnits k).hom]

/-- The line of the first divisor is induced from the pair. -/
theorem nonempty_hom_divisorPair_fst : Nonempty ((pointsStackMap X j₁).comp (divisorMap X κ₁) ⟶
    (divisorPair X j₁ j₂).comp (bunStackMap X (fst _ _))) :=
  nonempty_hom_bunStackMap (fst _ _) (E := divisorPair X j₁ j₂)
    (f := fun a => prodFst _ _ ≫ (divisorSection fun i => a.2 (j₁ i)).toFun)
    (s := fun a => divisorSection fun i => a.2 (j₁ i))
    (fun m => (prodMapOver_hom_fst_assoc _ _ _).trans (congrArg (prodFst _ _ ≫ ·)
      (divisorHom_comp_divisorSection m.1 fun i => congrFun m.2 (j₁ i))))
    (fun m => divisorHom_comp_divisorSection m.1 fun i => congrFun m.2 (j₁ i))
    (fun _ => hasRegularEquations_comp_divisorSection (flat_prodFst _ _))
    fun _ => ⟨prodFst _ _, comp_whiskerLeft_eqToHom X _ _, rfl, act_prodFst _ _⟩

/-- The line of the second divisor is induced from the pair. -/
theorem nonempty_hom_divisorPair_snd : Nonempty ((pointsStackMap X j₂).comp (divisorMap X κ₂) ⟶
    (divisorPair X j₁ j₂).comp (bunStackMap X (snd _ _))) :=
  nonempty_hom_bunStackMap (snd _ _) (E := divisorPair X j₁ j₂)
    (f := fun a => prodSnd _ _ ≫ (divisorSection fun i => a.2 (j₂ i)).toFun)
    (s := fun a => divisorSection fun i => a.2 (j₂ i))
    (fun m => (prodMapOver_hom_snd_assoc _ _ _).trans (congrArg (prodSnd _ _ ≫ ·)
      (divisorHom_comp_divisorSection m.1 fun i => congrFun m.2 (j₂ i))))
    (fun m => divisorHom_comp_divisorSection m.1 fun i => congrFun m.2 (j₂ i))
    (fun _ => hasRegularEquations_comp_divisorSection (flat_prodSnd _ _))
    fun _ => ⟨prodSnd _ _, (isPullback_prodFst _ _).w.symm.trans (comp_whiskerLeft_eqToHom X _ _),
      rfl, act_prodSnd _ _⟩

/-- **The line of a sum of divisors** is induced from the pair along the product of units. -/
theorem nonempty_hom_divisorPair_mul {j : κ → ι}
    (h : ∀ {S : Over (Spec (CommRingCat.of k))} (x : ι → (S ⟶ X)), (graphsIdeal fun i => x (j i)) =
      (graphsIdeal fun i => x (j₁ i)) * graphsIdeal fun i => x (j₂ i)) :
    Nonempty ((pointsStackMap X j).comp (divisorMap X κ) ⟶
      (divisorPair X j₁ j₂).comp (bunStackMap X MonObj.mul)) := by
  have hJ (a : (pointsStack X ι).obj) : (graphsIdeal fun i => a.2 (j i)).comap
      ((divisorLine fun i => a.2 (j₁ i)).prod (divisorLine fun i => a.2 (j₂ i))).proj.left =
        (lineZero k).comap (productFun (divisorSection fun i => a.2 (j₁ i))
          (divisorSection fun i => a.2 (j₂ i))).left :=
    (congrArg (Scheme.IdealSheafData.comap · _) (h a.2)).trans
      (comap_productFun (hasZeros_divisorSection _) (hasZeros_divisorSection _))
  refine nonempty_hom_bunStackMap MonObj.mul (E := divisorPair X j₁ j₂)
    (f := fun a => productFun (divisorSection fun i => a.2 (j₁ i))
      (divisorSection fun i => a.2 (j₂ i)))
    (s := fun a => divisorSection fun i => a.2 (j i))
    (fun m => comp_productFun
      (divisorHom_comp_divisorSection m.1 fun i => congrFun m.2 (j₁ i))
      (divisorHom_comp_divisorSection m.1 fun i => congrFun m.2 (j₂ i)))
    (fun m => divisorHom_comp_divisorSection m.1 fun i => congrFun m.2 (j i)) (fun a => ?_)
    fun a => ?_
  · exact hJ a ▸ hasRegularEquations_comap_proj (hasRegularEquations_graphsIdeal_family _) _
  · obtain ⟨e, h₁, h₂, h₃⟩ := SectionOfLine.exists_equivariant MonObj.mul
      (s := divisorSection fun i => a.2 (j i)) (act_productFun _ _)
      (hasRegularEquations_graphsIdeal_family _) (hJ a) (hasZeros_divisorSection _)
    exact ⟨e, h₁.trans (comp_whiskerLeft_eqToHom X _ _), h₂, h₃⟩

end MainEquivalence

end
