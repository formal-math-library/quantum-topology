/-
A chart over one end of data on a cylinder gives a chart over the other end.
-/
import Canon.Lemmas.TensorCat.GradedExtension.Classify.ChartTransport
import Canon.Lemmas.TensorCat.GradedExtension.Classify.Constant
import Canon.Lemmas.TensorCat.GradedExtension.Classify.UnitorComparison
import Canon.Lemmas.TensorCat.GradedExtension.ComparisonInduced
import Canon.Lemmas.TensorCat.Picard.Nerve.SphereClasses

/-!
# Charts along a cylinder

Let data on `J × Fin 2` have `C` on the vertical morphisms and let `K` be a chart of an extension
over the end `0`.  The unit laws carry the categories on the slanted and the top morphisms to
those on the bottom ones, and the associativity isomorphisms of the data show that composites go
to composites.  The comparisons so obtained are scaled to be exact on the tetrahedra with a
vertical morphism, and the pentagons make them exact at the end `1`.

* `TensorCat.BimodClass.AssocIso.nonempty_iso`: functors induced between two associative squares.
* `TensorCat.BimodClass.AssocIso.mul_eq_of_pentagon`: scalars between two pentagons.
* `TensorCat.GradedExtension.exists_chart_comparisons_of_cylinder`,
  `TensorCat.GradedExtension.exists_chart_of_cylinder`: the chart over the other end.
-/

noncomputable section

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction CategoryTheory.Prod

universe w t v' u'

variable {k : Type w} [Field k] {C : FinTensorCat.{w, w, w + 1} k}

private theorem units_eq_of_smul {A : FinBimodCat k C C}
    {W W₁ W₂ W₃ W' : A.carrier} (hW : ¬ IsZero W) {z₁ z₂ z₃ z₄ z₅ : kˣ} {x : W ⟶ W₁} {y : W₁ ⟶ W'}
    {a : W ⟶ W₂} {b : W₂ ⟶ W₃} {c : W₃ ⟶ W'} (R₀ : W ≅ W')
    (h : ((z₁ : k) • x) ≫ ((z₂ : k) • y) =
      ((z₃ : k) • a) ≫ ((z₄ : k) • b) ≫ ((z₅ : k) • c))
    (he : x ≫ y = a ≫ b ≫ c) (hR : R₀.hom = a ≫ b ≫ c) : z₁ * z₂ = z₃ * z₄ * z₅ := by
  refine Units.ext (BimodClass.smul_iso_hom_injective hW R₀ ?_)
  simp only [Linear.smul_comp, Linear.comp_smul, smul_smul, he, ← hR] at h
  simp only [Units.val_mul]
  convert h using 2
  all_goals ring

namespace BimodClass.AssocIso

open FinBimodCat

section Square

variable {M₁ M₂ M₃ M₁₂ M₂₃ X M₁' M₂' M₃' M₁₂' M₂₃' X' : FinBimodCat k C C}
  {cP : Composite M₁ M₂ M₁₂} {cX : Composite M₁₂ M₃ X} {cQ : Composite M₂ M₃ M₂₃}
  {cY : Composite M₁ M₂₃ X} {cP' : Composite M₁' M₂' M₁₂'} {cX' : Composite M₁₂' M₃' X'}
  {cQ' : Composite M₂' M₃' M₂₃'} {cY' : Composite M₁' M₂₃' X'}

/-- Between two squares with associativity isomorphisms the functors induced around the two
sides are isomorphic. -/
theorem nonempty_iso (e : AssocIso cP cX cQ cY) (e' : AssocIso cP' cX' cQ' cY') {F : M₁ ⟶ M₁'}
    {G : M₂ ⟶ M₂'} {H : M₃ ⟶ M₃'} {FG : M₁₂ ⟶ M₁₂'} {h : X ⟶ X'} {GH : M₂₃ ⟶ M₂₃'}
    {v : X ⟶ X'} (hP : cP.IsInduced cP' F G FG) (hX : cX.IsInduced cX' FG H h)
    (hQ : cQ.IsInduced cQ' G H GH) (hY : cY.IsInduced cY' F GH v) : Nonempty (h ≅ v) := by
  have ha : Composite.IsAssociator cP cX cQ cY (𝟙 X) :=
    ⟨cP.isBimoduleBalanced, cX.isBimoduleBalanced, cQ.isBimoduleBalanced,
      cY.isBimoduleBalanced, e.iso, e.isAssociatorIso⟩
  have ha' : Composite.IsAssociator cP' cX' cQ' cY' (𝟙 X') :=
    ⟨cP'.isBimoduleBalanced, cX'.isBimoduleBalanced, cQ'.isBimoduleBalanced,
      cY'.isBimoduleBalanced, e'.iso, e'.isAssociatorIso⟩
  obtain ⟨i⟩ := Composite.IsAssociator.nonempty_iso_comp ha ha' hP hX hQ hY
  exact ⟨(Bicategory.rightUnitor h).symm ≪≫ i ≪≫ Bicategory.leftUnitor v⟩

end Square

section Pentagon

variable {M₁ M₂ M₃ M₄ P Q R L R' Z : (brauerPicardClass k C).Obj}
  {c₁ : Composite M₁.1 M₂.1 P.1} {c₂ : Composite M₂.1 M₃.1 Q.1} {c₃ : Composite M₃.1 M₄.1 R.1}
  {c₄ : Composite P.1 M₃.1 L.1} {c₅ : Composite M₁.1 Q.1 L.1} {c₆ : Composite Q.1 M₄.1 R'.1}
  {c₇ : Composite M₂.1 R.1 R'.1} {c₈ : Composite L.1 M₄.1 Z.1} {c₉ : Composite P.1 R.1 Z.1}
  {c₀ : Composite M₁.1 R'.1 Z.1} {e₁ f₁ : AssocIso c₄ c₈ c₃ c₉}
  {e₂ f₂ : AssocIso c₁ c₉ c₇ c₀} {e₃ f₃ : AssocIso c₁ c₄ c₂ c₅}
  {e₄ f₄ : AssocIso c₅ c₈ c₆ c₀} {e₅ f₅ : AssocIso c₂ c₆ c₃ c₇}

/-- The scalars between the isomorphisms of two pentagons agree around the pentagon. -/
theorem mul_eq_of_pentagon [Simple (𝟙_ C.carrier)]
    (he : (brauerPicardClass k C).PentagonHolds e₁ e₂ e₃ e₄ e₅)
    {z₁ z₂ z₃ z₄ z₅ : kˣ}
    (h₁ : ∀ m n x, (f₁.iso m n x).hom = (z₁ : k) • (e₁.iso m n x).hom)
    (h₂ : ∀ m n x, (f₂.iso m n x).hom = (z₂ : k) • (e₂.iso m n x).hom)
    (h₃ : ∀ m n x, (f₃.iso m n x).hom = (z₃ : k) • (e₃.iso m n x).hom)
    (h₄ : ∀ m n x, (f₄.iso m n x).hom = (z₄ : k) • (e₄.iso m n x).hom)
    (h₅ : ∀ m n x, (f₅.iso m n x).hom = (z₅ : k) • (e₅.iso m n x).hom)
    (hf : (brauerPicardClass k C).PentagonHolds f₁ f₂ f₃ f₄ f₅) :
    z₁ * z₂ = z₃ * z₄ * z₅ := by
  obtain ⟨y, hy⟩ := Z.2.exists_not_isZero
  obtain ⟨u, d, π, hπ⟩ := c₈.exists_epi_pure y
  obtain ⟨u', c, π', hπ'⟩ := c₄.exists_epi_pure u
  obtain ⟨a, b, π'', hπ''⟩ := c₁.exists_epi_pure u'
  have i₁ := c₄.epi_map_app π'' c
  have i₂ := c₈.epi_map_app ((c₄.functor.functor.map π'').app c ≫ π') d
  let R₀ := (c₈.functor.functor.mapIso (e₃.iso a b c)).app d ≪≫
    e₄.iso a ((c₂.functor.functor.obj b).obj c) d ≪≫
      (c₀.functor.functor.obj a).mapIso (e₅.iso b c d)
  have key := hf a b c d
  erw [h₁, h₂, h₃, h₄, h₅, c₈.map_smul_left, c₀.map_smul_right] at key
  refine units_eq_of_smul (fun hz => hy (IsZero.of_epi ((c₈.functor.functor.map
    ((c₄.functor.functor.map π'').app c ≫ π')).app d ≫ π) hz)) R₀ key (he a b c d) rfl

end Pentagon

end BimodClass.AssocIso

namespace GradedExtension

variable {G : Type t} [Group G] {E : GradedExtension C G}

namespace Comparison

open FinBimodCat

variable [IsAlgClosed k] [Simple (𝟙_ C.carrier)]
  {M₁ M₂ M₃ M₁₂ M₂₃ X : FinBimodCat k C C} {cP : Composite M₁ M₂ M₁₂} {cX : Composite M₁₂ M₃ X}
  {cQ : Composite M₂ M₃ M₂₃} {cY : Composite M₁ M₂₃ X} {a₁ : M₁ ⟶ E.toBimod}
  {a₂ : M₂ ⟶ E.toBimod} {a₃ : M₃ ⟶ E.toBimod} {aP : M₁₂ ⟶ E.toBimod} {aQ : M₂₃ ⟶ E.toBimod}
  {q : X ⟶ E.toBimod} [(intoTotal q).Full] [(intoTotal q).Faithful]
  (α : BimodClass.AssocIso cP cX cQ cY) (hX : X.IsInvertible)

include hX

/-- A comparison on the second outer composite can be scaled to give `α`. -/
theorem exists_assocIso_eq_outer (kP : Comparison cP a₁ a₂ aP) (kX : Comparison cX aP a₃ q)
    (kQ : Comparison cQ a₂ a₃ aQ) (kY : Comparison cY a₁ aQ q) :
    ∃ kY', assocIso kP kX kQ kY' = α := by
  obtain ⟨β, hβ⟩ := BimodClass.AssocIso.exists_eq_smul hX (assocIso kP kX kQ kY) α
  refine ⟨kY.smul β⁻¹, BimodClass.AssocIso.ext' fun u v x => ?_⟩
  refine (assocMap_of_eq_smul (kP := kP) (kX := kX) (kQ := kQ) (kY := kY)
    (rP := 1) (rX := 1) (rQ := 1) (rY := β⁻¹) (by simp) (by simp)
    (by simp) (by simp) u v x).trans ?_
  simp [hβ, assocIso]

/-- A comparison on the first outer composite can be scaled to give `α`. -/
theorem exists_assocIso_eq_first (kP : Comparison cP a₁ a₂ aP) (kX : Comparison cX aP a₃ q)
    (kQ : Comparison cQ a₂ a₃ aQ) (kY : Comparison cY a₁ aQ q) :
    ∃ kX', assocIso kP kX' kQ kY = α := by
  obtain ⟨β, hβ⟩ := BimodClass.AssocIso.exists_eq_smul hX (assocIso kP kX kQ kY) α
  refine ⟨kX.smul β, BimodClass.AssocIso.ext' fun u v x => ?_⟩
  refine (assocMap_of_eq_smul (kP := kP) (kX := kX) (kQ := kQ) (kY := kY)
    (rP := 1) (rX := β) (rQ := 1) (rY := 1) (by simp) (by simp)
    (by simp) (by simp) u v x).trans ?_
  simp [hβ, assocIso]

/-- A comparison on the inner composite can be scaled to give `α`. -/
theorem exists_assocIso_eq_inner (kP : Comparison cP a₁ a₂ aP) (kX : Comparison cX aP a₃ q)
    (kQ : Comparison cQ a₂ a₃ aQ) (kY : Comparison cY a₁ aQ q) :
    ∃ kQ', assocIso kP kX kQ' kY = α := by
  obtain ⟨β, hβ⟩ := BimodClass.AssocIso.exists_eq_smul hX (assocIso kP kX kQ kY) α
  refine ⟨kQ.smul β⁻¹, BimodClass.AssocIso.ext' fun u v x => ?_⟩
  refine (assocMap_of_eq_smul (kP := kP) (kX := kX) (kQ := kQ) (kY := kY)
    (rP := 1) (rX := 1) (rQ := β⁻¹) (rY := 1) (by simp) (by simp)
    (by simp) (by simp) u v x).trans ?_
  simp [hβ, assocIso]

omit [IsAlgClosed k] [Simple (𝟙_ C.carrier)] hX in
/-- Comparisons pulled back along identities give the same associativity isomorphism. -/
theorem assocIso_precomp_refl [(intoTotal (𝟙 X ≫ q)).Full] [(intoTotal (𝟙 X ≫ q)).Faithful]
    (kP : Comparison cP a₁ a₂ aP) (kX : Comparison cX aP a₃ q)
    (kQ : Comparison cQ a₂ a₃ aQ) (kY : Comparison cY a₁ aQ q) :
    assocIso (kP.precomp cP.isInducedIso_refl) (kX.precomp cX.isInducedIso_refl)
      (kQ.precomp cQ.isInducedIso_refl) (kY.precomp cY.isInducedIso_refl) =
        assocIso kP kX kQ kY :=
  BimodClass.AssocIso.ext' fun u v x => by
    have h := assocMap_precomp cP.isInducedIso_refl cX.isInducedIso_refl cQ.isInducedIso_refl
      cY.isInducedIso_refl kP kX kQ kY u v x
    change (assocMap (kP.precomp cP.isInducedIso_refl) (kX.precomp cX.isInducedIso_refl)
        (kQ.precomp cQ.isInducedIso_refl) (kY.precomp cY.isInducedIso_refl) u v x).hom ≫ 𝟙 _ ≫
          (cY.functor.functor.obj u).map (𝟙 _) =
      𝟙 _ ≫ (cX.functor.functor.map (𝟙 ((cP.functor.functor.obj u).obj v))).app x ≫
        (assocMap kP kX kQ kY u v x).hom at h
    simpa [assocIso] using! h

end Comparison

section Pullback

variable {M N : FinBimodCat k C C} (Φ : N ⟶ M) (hΦ : Φ.toFunctor.IsEquivalence)
  (a : M ⟶ E.toBimod)

include hΦ

theorem intoTotal_comp_full [(intoTotal a).Full] : (intoTotal (Φ ≫ a)).Full :=
  inferInstanceAs (Φ.toFunctor ⋙ intoTotal a).Full

theorem intoTotal_comp_faithful [(intoTotal a).Faithful] : (intoTotal (Φ ≫ a)).Faithful :=
  inferInstanceAs (Φ.toFunctor ⋙ intoTotal a).Faithful

theorem essImage_intoTotal_comp (x : E.total.carrier) :
    (intoTotal a).essImage x ↔ (intoTotal (Φ ≫ a)).essImage x := by
  refine ⟨fun ⟨u, ⟨i⟩⟩ => ⟨Φ.toFunctor.objPreimage u,
    ⟨(intoTotal a).mapIso (Φ.toFunctor.objObjPreimageIso u) ≪≫ i⟩⟩, fun ⟨u, ⟨i⟩⟩ => ⟨_, ⟨i⟩⟩⟩

end Pullback

open FinBimodCat

variable {J : Type u'} [Category.{v'} J] {deg : ∀ {a b : J}, (a ⟶ b) → G}

/-- The morphism of the cylinder over `f` between the levels `i ≤ j`. -/
private abbrev step {a b : J} (f : a ⟶ b) (i j : Fin 2) (p : i ≤ j := by decide) :
    (a, i) ⟶ (b, j) :=
  f ×ₘ homOfLE p

private theorem step_comp {a b c : J} {f : a ⟶ b} {g : b ⟶ c} {h : a ⟶ c} (p : f ≫ g = h)
    {i j l : Fin 2} (q : i ≤ j) (r : j ≤ l) :
    step f i j q ≫ step g j l r = step h i l (q.trans r) :=
  Prod.ext p (Subsingleton.elim _ _)

private theorem exists_equiv_regular {X : (brauerPicardClass k C).Obj}
    (hX : X = (brauerPicardClass k C).unit) :
    ∃ J : X.1 ⟶ FinBimodCat.regular C, J.toFunctor.IsEquivalence := by
  subst hX
  exact ⟨𝟙 (FinBimodCat.regular C), inferInstanceAs (𝟭 C.carrier).IsEquivalence⟩

/-- A chart over the end `0` of data on a cylinder and equivalences of the vertical categories
with `C` give a chart over the end `1`, with identifications of the slanted categories compared
with those of the bottom and the top ones. -/
theorem exists_chart_comparisons_of_cylinder [IsAlgClosed k] [Simple (𝟙_ C.carrier)]
    {D : (brauerPicardClass k C).NerveData (J × Fin 2)}
    (U : ∀ j, (D.obj (𝟙 j ×ₘ homOfLE (Fin.zero_le (1 : Fin 2)))).1 ⟶ FinBimodCat.regular C)
    (hU : ∀ j, (U j).toFunctor.IsEquivalence)
    (K : E.Chart deg (D.comap (Prod.sectL J 0))) :
    ∃ (K' : E.Chart deg (D.comap (Prod.sectL J 1)))
      (q : ∀ {a b : J} (f : a ⟶ b),
        (D.obj (f ×ₘ homOfLE (Fin.zero_le (1 : Fin 2)))).1 ⟶ E.toBimod),
      ∀ {a b : J} (f : a ⟶ b), (intoTotal (q f)).Full ∧ (intoTotal (q f)).Faithful ∧
        Nonempty (Comparison (D.comp (f := f ×ₘ homOfLE (le_refl (0 : Fin 2)))
          (g := 𝟙 b ×ₘ homOfLE (Fin.zero_le (1 : Fin 2)))
          (h := f ×ₘ homOfLE (Fin.zero_le (1 : Fin 2)))
          (Prod.ext (Category.comp_id f) (Subsingleton.elim _ _)))
          (K.map f) (U b ≫ E.unitMap) (q f)) ∧
        Nonempty (Comparison (D.comp (f := 𝟙 a ×ₘ homOfLE (Fin.zero_le (1 : Fin 2)))
          (g := f ×ₘ homOfLE (le_refl (1 : Fin 2)))
          (h := f ×ₘ homOfLE (Fin.zero_le (1 : Fin 2)))
          (Prod.ext (Category.id_comp f) (Subsingleton.elim _ _)))
          (U a ≫ E.unitMap) (K'.map f) (q f)) := by
  let V : J → (brauerPicardClass k C).Obj := fun j => D.obj (step (𝟙 j) 0 1)
  let M : ∀ {a b : J}, (a ⟶ b) → (brauerPicardClass k C).Obj := fun f => D.obj (step f 0 0)
  let Q : ∀ {a b : J}, (a ⟶ b) → (brauerPicardClass k C).Obj := fun f => D.obj (step f 0 1)
  let N : ∀ {a b : J}, (a ⟶ b) → (brauerPicardClass k C).Obj := fun f => D.obj (step f 1 1)
  let cR : ∀ {a b : J} (f : a ⟶ b), Composite (M f).1 (V b).1 (Q f).1 := fun f =>
    D.comp (step_comp (Category.comp_id f) _ _)
  let cL : ∀ {a b : J} (f : a ⟶ b), Composite (V a).1 (N f).1 (Q f).1 := fun f =>
    D.comp (step_comp (Category.id_comp f) _ _)
  let c₀ : ∀ {a b c : J} {f : a ⟶ b} {g : b ⟶ c} {h : a ⟶ c} (_ : f ≫ g = h),
      Composite (M f).1 (M g).1 (M h).1 := fun p => D.comp (step_comp p _ _)
  let cA : ∀ {a b c : J} {f : a ⟶ b} {g : b ⟶ c} {h : a ⟶ c} (_ : f ≫ g = h),
      Composite (M f).1 (Q g).1 (Q h).1 := fun p => D.comp (step_comp p _ _)
  let cB : ∀ {a b c : J} {f : a ⟶ b} {g : b ⟶ c} {h : a ⟶ c} (_ : f ≫ g = h),
      Composite (Q f).1 (N g).1 (Q h).1 := fun p => D.comp (step_comp p _ _)
  let cC : ∀ {a b c : J} {f : a ⟶ b} {g : b ⟶ c} {h : a ⟶ c} (_ : f ≫ g = h),
      Composite (N f).1 (N g).1 (N h).1 := fun p => D.comp (step_comp p _ _)
  let α : ∀ {a b : J} (f : a ⟶ b), (M f).1 ⟶ E.toBimod := fun f => K.map f
  have hαf : ∀ {a b : J} (f : a ⟶ b), (intoTotal (α f)).Full := fun f => K.full f
  have hαt : ∀ {a b : J} (f : a ⟶ b), (intoTotal (α f)).Faithful := fun f => K.faithful f
  let κ : ∀ {a b c : J} {f : a ⟶ b} {g : b ⟶ c} {h : a ⟶ c} (p : f ≫ g = h),
      Comparison (c₀ p) (α f) (α g) (α h) := fun p => K.cmp p
  -- the slanted categories go to the bottom ones, and so do the top ones
  have exR : ∀ {a b : J} (f : a ⟶ b), ∃ H : (Q f).1 ⟶ (M f).1,
      (cR f).IsInduced (Composite.rightUnit _) (𝟙 _) (U b) H ∧ H.toFunctor.IsEquivalence :=
    fun {a b} f => (cR f).exists_isInduced_isEquivalence _ _ _
      (inferInstanceAs (𝟭 _).IsEquivalence) (hU b)
  choose HR hR hRe using @exR
  have exΦ : ∀ {a b : J} (f : a ⟶ b), ∃ (HL : (Q f).1 ⟶ (N f).1) (Φ : (N f).1 ⟶ (M f).1),
      (cL f).IsInduced (Composite.leftUnit _) (U a) (𝟙 _) HL ∧ HL.toFunctor.IsEquivalence ∧
        Φ.toFunctor.IsEquivalence ∧ Nonempty (HL ≫ Φ ≅ HR f) := by
    intro a b f
    obtain ⟨HL, hL, hLe⟩ := (cL f).exists_isInduced_isEquivalence (Composite.leftUnit _) (U a)
      (𝟙 _) (hU a) (inferInstanceAs (𝟭 _).IsEquivalence)
    obtain ⟨L', ⟨η₁⟩, ⟨η₂⟩⟩ := exists_inverse_of_isEquivalence HL hLe
    have : L'.toFunctor.IsEquivalence := Functor.IsEquivalence.mk' HL.toFunctor
      (toFunctorIso η₂).symm (toFunctorIso η₁)
    have := hRe f
    exact ⟨HL, L' ≫ HR f, hL, hLe,
      inferInstanceAs (L'.toFunctor ⋙ (HR f).toFunctor).IsEquivalence,
      ⟨(Bicategory.associator _ _ _).symm ≪≫ Bicategory.whiskerRightIso η₁ _ ≪≫
        Bicategory.leftUnitor _⟩⟩
  choose HL Φ hL hLe hΦ hLΦ using @exΦ
  have natL : ∀ {a b : J} (f : a ⟶ b) {M' : FinBimodCat k C C} (F : (N f).1 ⟶ M'),
      (cL f).IsInduced (Composite.leftUnit M') (U a) F (HL f ≫ F) := fun {a b} f {M'} F =>
    IsInducedFunctor.congr (Composite.leftUnit M').isBimoduleBalanced
      (Bicategory.rightUnitor (U a)) (Bicategory.leftUnitor F)
      (IsInducedFunctor.comp (hL f) (isInducedFunctor_ofLeftAction
        (N f).1.leftAction_bilinear M'.leftAction_bilinear F))
  have hΦR : ∀ {a b : J} (f : a ⟶ b),
      (cL f).IsInduced (Composite.leftUnit _) (U a) (Φ f) (HR f) := fun f =>
    IsInducedFunctor.of_iso (hLΦ f).some (natL f (Φ f))
  -- composites go to composites
  have hA : ∀ {a b c : J} {f : a ⟶ b} {g : b ⟶ c} {h : a ⟶ c} (p : f ≫ g = h),
      (cA p).IsInduced (c₀ p) (𝟙 _) (HR g) (HR h) := by
    intro a b c f g h p
    obtain ⟨v, hv', -⟩ := (cA p).exists_isInduced_isEquivalence (c₀ p) (𝟙 _) (HR g)
      (inferInstanceAs (𝟭 _).IsEquivalence) (hRe g)
    obtain ⟨i⟩ := BimodClass.AssocIso.nonempty_iso
      (D.assoc (step_comp p _ _) (step_comp (Category.comp_id g) _ _)
        (step_comp (Category.comp_id h) _ _) (step_comp p _ _))
      (Comparison.assocIso (κ p) (rightUnitorComparison (α h)) (rightUnitorComparison (α g))
        (κ p))
      ⟨_, (c₀ p).isInducedIso_refl⟩ (hR h) (hR g) hv'
    exact IsInducedFunctor.of_iso i.symm hv'
  have hB : ∀ {a b c : J} {f : a ⟶ b} {g : b ⟶ c} {h : a ⟶ c} (p : f ≫ g = h),
      (cB p).IsInduced (c₀ p) (HR f) (Φ g) (HR h) := by
    intro a b c f g h p
    obtain ⟨v, hv', -⟩ := (cB p).exists_isInduced_isEquivalence (c₀ p) (HR f) (Φ g)
      (hRe f) (hΦ g)
    obtain ⟨i⟩ := BimodClass.AssocIso.nonempty_iso
      (D.assoc (step_comp (Category.comp_id f) _ _) (step_comp (Category.id_comp g) _ _)
        (step_comp p _ _) (step_comp p _ _))
      (Comparison.assocIso (rightUnitorComparison (α f)) (κ p) (leftUnitorComparison (α g))
        (κ p))
      (hR f) hv' (hΦR g) (hA p)
    exact IsInducedFunctor.of_iso i hv'
  have hC : ∀ {a b c : J} {f : a ⟶ b} {g : b ⟶ c} {h : a ⟶ c} (p : f ≫ g = h),
      (cC p).IsInduced (c₀ p) (Φ f) (Φ g) (Φ h) := by
    intro a b c f g h p
    obtain ⟨Ψ, hΨ, -⟩ := (cC p).exists_isInduced_isEquivalence (c₀ p) (Φ f) (Φ g) (hΦ f) (hΦ g)
    obtain ⟨i⟩ := BimodClass.AssocIso.nonempty_iso
      (D.assoc (step_comp (Category.id_comp f) _ _) (step_comp p _ _) (step_comp p _ _)
        (step_comp (Category.id_comp h) _ _))
      (Comparison.assocIso (leftUnitorComparison (α f)) (κ p) (κ p)
        (leftUnitorComparison (α h)))
      (hΦR f) (hB p) hΨ (natL h Ψ)
    obtain ⟨L', -, ⟨η⟩⟩ := exists_inverse_of_isEquivalence (HL h) (hLe h)
    refine IsInducedFunctor.of_iso ?_ hΨ
    exact (Bicategory.leftUnitor Ψ).symm ≪≫ Bicategory.whiskerRightIso η.symm Ψ ≪≫
      Bicategory.associator _ _ _ ≪≫
      Bicategory.whiskerLeftIso L' (i.symm ≪≫ (hLΦ h).some.symm) ≪≫
      (Bicategory.associator _ _ _).symm ≪≫ Bicategory.whiskerRightIso η (Φ h) ≪≫
      Bicategory.leftUnitor (Φ h)
  -- the identifications of the bottom, vertical, slanted and top categories
  let m₀ : ∀ {a b : J} (f : a ⟶ b), (M f).1 ⟶ E.toBimod := fun f => 𝟙 _ ≫ α f
  let m₁ : ∀ {a b : J} (f : a ⟶ b), (N f).1 ⟶ E.toBimod := fun f => Φ f ≫ α f
  let m₂ : ∀ {a b : J} (f : a ⟶ b), (Q f).1 ⟶ E.toBimod := fun f => HR f ≫ α f
  let mv : ∀ j : J, (V j).1 ⟶ E.toBimod := fun j => U j ≫ E.unitMap
  have : ∀ {a b : J} (f : a ⟶ b), (intoTotal (m₀ f)).Full := fun f =>
    intoTotal_comp_full _ (inferInstanceAs (𝟭 _).IsEquivalence) _
  have : ∀ {a b : J} (f : a ⟶ b), (intoTotal (m₀ f)).Faithful := fun f =>
    intoTotal_comp_faithful _ (inferInstanceAs (𝟭 _).IsEquivalence) _
  have : ∀ {a b : J} (f : a ⟶ b), (intoTotal (m₁ f)).Full := fun f =>
    intoTotal_comp_full _ (hΦ f) _
  have : ∀ {a b : J} (f : a ⟶ b), (intoTotal (m₁ f)).Faithful := fun f =>
    intoTotal_comp_faithful _ (hΦ f) _
  have : ∀ {a b : J} (f : a ⟶ b), (intoTotal (m₂ f)).Full := fun f =>
    intoTotal_comp_full _ (hRe f) _
  have : ∀ {a b : J} (f : a ⟶ b), (intoTotal (m₂ f)).Faithful := fun f =>
    intoTotal_comp_faithful _ (hRe f) _
  let κ₀ : ∀ {a b c : J} {f : a ⟶ b} {g : b ⟶ c} {h : a ⟶ c} (p : f ≫ g = h),
      Comparison (c₀ p) (m₀ f) (m₀ g) (m₀ h) := fun p => (κ p).precomp (c₀ p).isInducedIso_refl
  let τ : ∀ {a b : J} (f : a ⟶ b), Comparison (cR f) (m₀ f) (mv b) (m₂ f) := fun f =>
    (rightUnitorComparison (α f)).precomp (hR f).choose_spec
  let σ : ∀ {a b : J} (f : a ⟶ b), Comparison (cL f) (mv a) (m₁ f) (m₂ f) := fun f =>
    (leftUnitorComparison (α f)).precomp (hΦR f).choose_spec
  -- exact comparisons on the tetrahedra with a vertical morphism
  have exA : ∀ {a b c : J} {f : a ⟶ b} {g : b ⟶ c} {h : a ⟶ c} (p : f ≫ g = h),
      ∃ κA : Comparison (cA p) (m₀ f) (m₂ g) (m₂ h),
        Comparison.assocIso (κ₀ p) (τ h) (τ g) κA =
          D.assoc (step_comp p _ _) (step_comp (Category.comp_id g) _ _)
            (step_comp (Category.comp_id h) _ _) (step_comp p _ _) :=
    fun {_ _ _ _ _ h} p => Comparison.exists_assocIso_eq_outer _ (Q h).2 (κ₀ p) (τ h) (τ _)
      ((κ p).precomp (hA p).choose_spec)
  choose κA hκA using @exA
  have exB : ∀ {a b c : J} {f : a ⟶ b} {g : b ⟶ c} {h : a ⟶ c} (p : f ≫ g = h),
      ∃ κB : Comparison (cB p) (m₂ f) (m₁ g) (m₂ h),
        Comparison.assocIso (τ f) κB (σ g) (κA p) =
          D.assoc (step_comp (Category.comp_id f) _ _) (step_comp (Category.id_comp g) _ _)
            (step_comp p _ _) (step_comp p _ _) :=
    fun {_ _ _ _ _ h} p => Comparison.exists_assocIso_eq_first _ (Q h).2 (τ _)
      ((κ p).precomp (hB p).choose_spec) (σ _) (κA p)
  choose κB hκB using @exB
  have exC : ∀ {a b c : J} {f : a ⟶ b} {g : b ⟶ c} {h : a ⟶ c} (p : f ≫ g = h),
      ∃ κC : Comparison (cC p) (m₁ f) (m₁ g) (m₁ h),
        Comparison.assocIso (σ f) (κB p) κC (σ h) =
          D.assoc (step_comp (Category.id_comp f) _ _) (step_comp p _ _) (step_comp p _ _)
            (step_comp (Category.id_comp h) _ _) :=
    fun {_ _ _ _ _ h} p => Comparison.exists_assocIso_eq_inner _ (Q h).2 (σ _) (κB p)
      ((κ p).precomp (hC p).choose_spec) (σ h)
  choose κC hκC using @exC
  -- isomorphisms that differ by a scalar equal to one are equal
  have same : ∀ {M₁ M₂ M₃ M₁₂ M₂₃ X : FinBimodCat k C C} {cP : Composite M₁ M₂ M₁₂}
      {cX : Composite M₁₂ M₃ X} {cQ : Composite M₂ M₃ M₂₃} {cY : Composite M₁ M₂₃ X}
      {e e' : BimodClass.AssocIso cP cX cQ cY}, e = e' →
      ∀ m n x, (e.iso m n x).hom = ((1 : kˣ) : k) • (e'.iso m n x).hom := by
    intro M₁ M₂ M₃ M₁₂ M₂₃ X cP cX cQ cY e e' h m n x
    simp [h]
  have eq_of_one : ∀ {M₁ M₂ M₃ M₁₂ M₂₃ X : FinBimodCat k C C} {cP : Composite M₁ M₂ M₁₂}
      {cX : Composite M₁₂ M₃ X} {cQ : Composite M₂ M₃ M₂₃} {cY : Composite M₁ M₂₃ X}
      {e e' : BimodClass.AssocIso cP cX cQ cY} {z : kˣ}, z = 1 →
      (∀ m n x, (e'.iso m n x).hom = (z : k) • (e.iso m n x).hom) → e' = e := by
    intro M₁ M₂ M₃ M₁₂ M₂₃ X cP cX cQ cY e e' z hz h
    subst hz
    exact BimodClass.AssocIso.ext' fun m n x => by simpa using h m n x
  have h₀ : ∀ {a b c d : J} {f : a ⟶ b} {g : b ⟶ c} {l : c ⟶ d} {fg : a ⟶ c} {gl : b ⟶ d}
      {m : a ⟶ d} (p : f ≫ g = fg) (q : g ≫ l = gl) (p' : fg ≫ l = m) (q' : f ≫ gl = m),
      Comparison.assocIso (κ₀ p) (κ₀ p') (κ₀ q) (κ₀ q') =
        D.assoc (step_comp p _ _) (step_comp q _ _) (step_comp p' _ _) (step_comp q' _ _) :=
    fun p q p' q' => (Comparison.assocIso_precomp_refl (κ p) (κ p') (κ q) (κ q')).trans
      (K.assoc_eq p q p' q')
  have z₀ : (0 : Fin 2) ≤ 0 := le_rfl
  have u₀ : (0 : Fin 2) ≤ 1 := Fin.zero_le 1
  have o₀ : (1 : Fin 2) ≤ 1 := le_rfl
  -- two bottom morphisms and a slanted one
  have h₁ : ∀ {a b c d : J} {f : a ⟶ b} {g : b ⟶ c} {l : c ⟶ d} {fg : a ⟶ c} {gl : b ⟶ d}
      {m : a ⟶ d} (p : f ≫ g = fg) (q : g ≫ l = gl) (p' : fg ≫ l = m) (q' : f ≫ gl = m),
      Comparison.assocIso (κ₀ p) (κA p') (κA q) (κA q') =
        D.assoc (step_comp p _ _) (step_comp q _ _) (step_comp p' _ _) (step_comp q' _ _) := by
    intro a b c d f g l fg gl m p q p' q'
    obtain ⟨z, hz⟩ := BimodClass.AssocIso.exists_eq_smul (Q m).2
      (D.assoc (step_comp p _ _) (step_comp q _ _) (step_comp p' _ _) (step_comp q' _ _))
      (Comparison.assocIso (κ₀ p) (κA p') (κA q) (κA q'))
    refine eq_of_one ?_ hz
    have key := BimodClass.AssocIso.mul_eq_of_pentagon
      (D.pentagon (step_comp p z₀ z₀) (step_comp q z₀ z₀) (step_comp (Category.comp_id l) z₀ u₀)
        (step_comp p' z₀ z₀) (step_comp q' z₀ z₀) (step_comp (Category.comp_id gl) z₀ u₀)
        (step_comp q z₀ u₀) (step_comp (Category.comp_id m) z₀ u₀) (step_comp p' z₀ u₀)
        (step_comp q' z₀ u₀))
      (same (hκA p')) hz (same (h₀ p q p' q')) (same (hκA q')) (same (hκA q))
      (Comparison.assocIso_pentagon (κ₀ p) (κ₀ q) (τ l) (κ₀ p') (κ₀ q') (τ gl) (κA q) (τ m)
        (κA p') (κA q'))
    simpa [eq_comm] using key
  -- a bottom, a slanted and a top morphism
  have h₂ : ∀ {a b c d : J} {f : a ⟶ b} {g : b ⟶ c} {l : c ⟶ d} {fg : a ⟶ c} {gl : b ⟶ d}
      {m : a ⟶ d} (p : f ≫ g = fg) (q : g ≫ l = gl) (p' : fg ≫ l = m) (q' : f ≫ gl = m),
      Comparison.assocIso (κA p) (κB p') (κB q) (κA q') =
        D.assoc (step_comp p _ _) (step_comp q _ _) (step_comp p' _ _) (step_comp q' _ _) := by
    intro a b c d f g l fg gl m p q p' q'
    obtain ⟨z, hz⟩ := BimodClass.AssocIso.exists_eq_smul (Q m).2
      (D.assoc (step_comp p _ _) (step_comp q _ _) (step_comp p' _ _) (step_comp q' _ _))
      (Comparison.assocIso (κA p) (κB p') (κB q) (κA q'))
    refine eq_of_one ?_ hz
    have key := BimodClass.AssocIso.mul_eq_of_pentagon
      (D.pentagon (step_comp p z₀ z₀) (step_comp (Category.comp_id g) z₀ u₀)
        (step_comp (Category.id_comp l) u₀ o₀) (step_comp (Category.comp_id fg) z₀ u₀)
        (step_comp p z₀ u₀) (step_comp q u₀ o₀) (step_comp q z₀ u₀) (step_comp p' u₀ o₀)
        (step_comp p' z₀ u₀) (step_comp q' z₀ u₀))
      (same (hκB p')) (same (h₁ p q p' q')) (same (hκA p)) hz (same (hκB q))
      (Comparison.assocIso_pentagon (κ₀ p) (τ g) (σ l) (τ fg) (κA p) (κB q) (κA q) (κB p')
        (κA p') (κA q'))
    simpa [eq_comm] using key
  -- a slanted and two top morphisms
  have h₃ : ∀ {a b c d : J} {f : a ⟶ b} {g : b ⟶ c} {l : c ⟶ d} {fg : a ⟶ c} {gl : b ⟶ d}
      {m : a ⟶ d} (p : f ≫ g = fg) (q : g ≫ l = gl) (p' : fg ≫ l = m) (q' : f ≫ gl = m),
      Comparison.assocIso (κB p) (κB p') (κC q) (κB q') =
        D.assoc (step_comp p _ _) (step_comp q _ _) (step_comp p' _ _) (step_comp q' _ _) := by
    intro a b c d f g l fg gl m p q p' q'
    obtain ⟨z, hz⟩ := BimodClass.AssocIso.exists_eq_smul (Q m).2
      (D.assoc (step_comp p _ _) (step_comp q _ _) (step_comp p' _ _) (step_comp q' _ _))
      (Comparison.assocIso (κB p) (κB p') (κC q) (κB q'))
    refine eq_of_one ?_ hz
    have key := BimodClass.AssocIso.mul_eq_of_pentagon
      (D.pentagon (step_comp (Category.comp_id f) z₀ u₀) (step_comp (Category.id_comp g) u₀ o₀)
        (step_comp q o₀ o₀) (step_comp p u₀ o₀) (step_comp p z₀ u₀) (step_comp q u₀ o₀)
        (step_comp (Category.id_comp gl) u₀ o₀) (step_comp p' u₀ o₀) (step_comp q' u₀ o₀)
        (step_comp q' z₀ u₀))
      hz (same (hκB q')) (same (hκB p)) (same (h₂ p q p' q')) (same (hκC q))
      (Comparison.assocIso_pentagon (τ f) (σ g) (κC q) (κB p) (κA p) (κB q) (σ gl) (κB p')
        (κB q') (κA q'))
    simpa [eq_comm] using key
  have h₄ : ∀ {a b c d : J} {f : a ⟶ b} {g : b ⟶ c} {l : c ⟶ d} {fg : a ⟶ c} {gl : b ⟶ d}
      {m : a ⟶ d} (p : f ≫ g = fg) (q : g ≫ l = gl) (p' : fg ≫ l = m) (q' : f ≫ gl = m),
      Comparison.assocIso (κC p) (κC p') (κC q) (κC q') =
        D.assoc (step_comp p _ _) (step_comp q _ _) (step_comp p' _ _) (step_comp q' _ _) := by
    intro a b c d f g l fg gl m p q p' q'
    obtain ⟨z, hz⟩ := BimodClass.AssocIso.exists_eq_smul (N m).2
      (D.assoc (step_comp p _ _) (step_comp q _ _) (step_comp p' _ _) (step_comp q' _ _))
      (Comparison.assocIso (κC p) (κC p') (κC q) (κC q'))
    refine eq_of_one ?_ hz
    have key := BimodClass.AssocIso.mul_eq_of_pentagon
      (D.pentagon (step_comp (Category.id_comp f) u₀ o₀) (step_comp p o₀ o₀) (step_comp q o₀ o₀)
        (step_comp p u₀ o₀) (step_comp (Category.id_comp fg) u₀ o₀) (step_comp p' o₀ o₀)
        (step_comp q' o₀ o₀) (step_comp p' u₀ o₀) (step_comp q' u₀ o₀)
        (step_comp (Category.id_comp m) u₀ o₀))
      (same (h₃ p q p' q')) (same (hκC q')) (same (hκC p)) (same (hκC p')) hz
        (Comparison.assocIso_pentagon (σ f) (κC p) (κC q) (κB p) (σ fg) (κC p') (κC q') (κB p')
        (κB q') (σ m))
    simpa [eq_comm] using key
  refine ⟨
    { map := fun f => m₁ f
      full := fun f => inferInstanceAs (intoTotal (m₁ f)).Full
      faithful := fun f => inferInstanceAs (intoTotal (m₁ f)).Faithful
      essImage := fun f x => (K.essImage f x).trans (essImage_intoTotal_comp _ (hΦ f) _ x)
      cmp := fun p => κC p
      assoc_eq := fun p q p' q' => h₄ p q p' q' }, fun f => m₂ f,
    fun f => ⟨inferInstanceAs (intoTotal (m₂ f)).Full,
      inferInstanceAs (intoTotal (m₂ f)).Faithful,
      ⟨(τ f).transport (Bicategory.leftUnitor (α f)) (Iso.refl _) (Iso.refl _)⟩, ⟨σ f⟩⟩⟩

/-- A chart over the end `0` of data on a cylinder with `C` on the vertical morphisms gives a
chart over the end `1`. -/
theorem exists_chart_of_cylinder [IsAlgClosed k] [Simple (𝟙_ C.carrier)]
    {D : (brauerPicardClass k C).NerveData (J × Fin 2)}
    (hv : ∀ j, D.obj ((Prod.sectR j (Fin 2)).map (homOfLE (Fin.zero_le 1))) =
      (brauerPicardClass k C).unit)
    (K : E.Chart deg (D.comap (Prod.sectL J 0))) :
    Nonempty (E.Chart deg (D.comap (Prod.sectL J 1))) := by
  choose U hU using fun j => exists_equiv_regular (hv j)
  obtain ⟨K', -⟩ := exists_chart_comparisons_of_cylinder U hU K
  exact ⟨K'⟩

end GradedExtension

end TensorCat

end
