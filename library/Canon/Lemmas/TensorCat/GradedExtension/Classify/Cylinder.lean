/-
Cylinders between data charted by the same extension.
-/
import Canon.Lemmas.TensorCat.GradedExtension.Classify.Constant
import Canon.Lemmas.TensorCat.GradedExtension.Classify.CylinderMap
import Canon.Lemmas.TensorCat.GradedExtension.Classify.Normalise
import Canon.Lemmas.TensorCat.Picard.CrossedGlue.ClassifyFrame

/-!
# Data charted by one extension are joined by a cylinder

Two based data charted by one extension are the ends of data on the cylinder constant on the
line over the base object, so their simplicial maps are homotopic relative to the base vertex.

* `TensorCat.GradedExtension.exists_composite_comparison_of_essImage`: identifications with
  components have a composite with a comparison.
* `TensorCat.GradedExtension.exists_cylinder_of_normalised`,
  `TensorCat.GradedExtension.exists_cylinder`: the cylinder.
* `TensorCat.BimodClass.NerveData.exists_homotopy_iff_isConstant`: based homotopies are data on
  the cylinder constant on the line over the base object.
-/

noncomputable section

namespace TensorCat

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite Simplicial SSet

open scoped MonoidalLeftAction MonoidalRightAction

universe w t

namespace BimodClass.NerveData

variable {k : Type w} [Field k] {C : FinTensorCat.{w, w, w + 1} k}

/-- Constant data have the degenerate simplices of the base vertex. -/
theorem isConstant_iff_simplex {I : Type*} [Category I]
    (D : (brauerPicardClass k C).NerveData I) :
    D.IsConstant ↔ ∀ {n : ℕ} (τ : ComposableArrows I n),
      D.simplex τ = (brauerPicardVertex C).pullback _ (OrderHom.const _ (0 : Fin 1)) := by
  refine ⟨fun h n τ => Simplex.ext' (fun _ _ _ => h.obj_eq _) (fun _ _ => h.comp_heq _)
    (fun _ _ _ => h.assoc_heq _ _ _ _), fun h => ⟨?_, ?_, ?_⟩⟩
  · intro a b f
    exact congrArg (fun x => x.edge (0 : Fin 2) 1 (Fin.zero_le _)) (h (ComposableArrows.mk₁ f))
  · intro a b c f g l p
    subst p
    exact congr_arg_heq (fun x => x.triangle (i := (0 : Fin 3)) (j := 1) (l := 2) (by decide)
      (by decide)) (h (ComposableArrows.mk₂ f g))
  · intro a b c d f g l fg gl m p q p' q'
    subst p q q'
    exact congr_arg_heq (fun x => x.tetrahedron (i := (0 : Fin 4)) (j := 1) (l := 2) (m := 3)
      (by decide) (by decide) (by decide)) (h (ComposableArrows.mk₃ f g l))

variable {J : Type} [Category.{w + 2} J]

/-- Based maps are homotopic relative to the base vertex when they are the ends of data on the
cylinder constant on the line over the base object. -/
theorem exists_homotopy_iff_isConstant (φ₀ φ₁ : nerve J ⟶ brauerPicardSSet C) (j : J)
    (hφ : φ₀.app (op ⦋0⦌) (ComposableArrows.mk₀ j) = brauerPicardVertex C) :
    (∃ K : nerve J ⊗ Δ[1] ⟶ brauerPicardSSet C, ι₀ ≫ K = φ₀ ∧ ι₁ ≫ K = φ₁ ∧
      (Subcomplex.ofSimplex (X := nerve J) (n := 0) (ComposableArrows.mk₀ j)).ι ▷ Δ[1] ≫ K =
        fst _ _ ≫ (Subcomplex.ofSimplex (X := nerve J) (n := 0) (ComposableArrows.mk₀ j)).ι ≫
          φ₀) ↔
    ∃ D : (brauerPicardClass k C).NerveData (J × Fin 2),
      (D.comap (Prod.sectL J 0)).toMap = φ₀ ∧ (D.comap (Prod.sectL J 1)).toMap = φ₁ ∧
        (D.comap (Prod.sectR j (Fin 2))).IsConstant := by
  have hv : ∀ {n : ℕ}, value (S := brauerPicardClass k C) φ₀ (n := n) ((Functor.const _).obj j) =
      (brauerPicardVertex C).pullback _ (OrderHom.const _ (0 : Fin 1)) := fun {n} =>
    (value_const (S := brauerPicardClass k C) φ₀ j).trans
      (congrArg (fun x => Simplex.pullback (brauerPicardClass k C) x
        (OrderHom.const (Fin (n + 1)) (0 : Fin 1))) hφ)
  refine (exists_homotopy_iff (S := brauerPicardClass k C) φ₀ φ₁ j).trans
    (exists_congr fun D => and_congr Iff.rfl (and_congr Iff.rfl ?_))
  rw [isConstant_iff_simplex]
  exact ⟨fun h n τ => (h τ).trans hv, fun h n τ => (h τ).trans hv.symm⟩

end BimodClass.NerveData

namespace GradedExtension

variable {k : Type w} [Field k] {C : FinTensorCat.{w, w, w + 1} k} {G : Type t} [Group G]
  {E : GradedExtension C G}

/-- Fully faithful functors onto the components of degree `g`, `h` and `g * h` have a composite
with a comparison. -/
theorem exists_composite_comparison_of_essImage {M N Q : FinBimodCat k C C} {g h m : G}
    (p : g * h = m) (a : M ⟶ E.toBimod) (b : N ⟶ E.toBimod) (q : Q ⟶ E.toBimod)
    [(intoTotal a).Full] [(intoTotal a).Faithful] [(intoTotal b).Full] [(intoTotal b).Faithful]
    [(intoTotal q).Full] [(intoTotal q).Faithful]
    (ha : ∀ x, E.grading.component g x ↔ (intoTotal a).essImage x)
    (hb : ∀ x, E.grading.component h x ↔ (intoTotal b).essImage x)
    (hq : ∀ x, E.grading.component m x ↔ (intoTotal q).essImage x) :
    ∃ c : FinBimodCat.Composite M N Q, Nonempty (Comparison c a b q) := by
  have ha' := fun u => (ha _).2 (Functor.obj_mem_essImage (intoTotal a) u)
  have hb' := fun u => (hb _).2 (Functor.obj_mem_essImage (intoTotal b) u)
  have hq' := fun u => (hq _).2 (Functor.obj_mem_essImage (intoTotal q) u)
  obtain ⟨c, ⟨κ⟩⟩ := exists_composite_comparison p (componentLift a ha')
    (isEquivalence_componentLift a ha' fun x => (ha x).1) (componentLift b hb')
    (isEquivalence_componentLift b hb' fun x => (hb x).1) (componentLift q hq')
    (isEquivalence_componentLift q hq' fun x => (hq x).1)
  exact ⟨c, ⟨
    { iso := κ.iso
      naturality_left := κ.naturality_left
      naturality_right := κ.naturality_right
      balancing := fun u β v => by
        rw [← leftLineator_componentLift b hb', ← rightLineator_componentLift a ha']
        exact κ.balancing u β v
      left := fun d u v => by
        rw [← leftLineator_componentLift a ha', ← leftLineator_componentLift q hq']
        exact κ.left d u v
      right := fun u v d => by
        rw [← rightLineator_componentLift b hb', ← rightLineator_componentLift q hq']
        exact κ.right u v d }⟩⟩

theorem Comparison.assocIso_congr {M₁ M₂ M₃ M₁₂ M₂₃ X : FinBimodCat k C C}
    {cP cP' : FinBimodCat.Composite M₁ M₂ M₁₂} {cX cX' : FinBimodCat.Composite M₁₂ M₃ X}
    {cQ cQ' : FinBimodCat.Composite M₂ M₃ M₂₃} {cY cY' : FinBimodCat.Composite M₁ M₂₃ X}
    {a₁ : M₁ ⟶ E.toBimod} {a₂ : M₂ ⟶ E.toBimod} {a₃ : M₃ ⟶ E.toBimod}
    {aP : M₁₂ ⟶ E.toBimod} {aQ : M₂₃ ⟶ E.toBimod} {q : X ⟶ E.toBimod}
    [(intoTotal q).Full] [(intoTotal q).Faithful]
    {kP : Comparison cP a₁ a₂ aP} {kX : Comparison cX aP a₃ q}
    {kQ : Comparison cQ a₂ a₃ aQ} {kY : Comparison cY a₁ aQ q}
    {kP' : Comparison cP' a₁ a₂ aP} {kX' : Comparison cX' aP a₃ q}
    {kQ' : Comparison cQ' a₂ a₃ aQ} {kY' : Comparison cY' a₁ aQ q}
    (hP : cP = cP') (hX : cX = cX') (hQ : cQ = cQ') (hY : cY = cY') (hkP : HEq kP kP')
    (hkX : HEq kX kX') (hkQ : HEq kQ kQ') (hkY : HEq kY kY') :
    HEq (assocIso kP kX kQ kY) (assocIso kP' kX' kQ' kY') := by
  subst hP hX hQ hY
  obtain rfl := eq_of_heq hkP
  obtain rfl := eq_of_heq hkX
  obtain rfl := eq_of_heq hkQ
  obtain rfl := eq_of_heq hkY
  rfl

variable (E) in
theorem exists_unitComparison_of_heq {X Y : (brauerPicardClass k C).Obj}
    (hX : X = (brauerPicardClass k C).unit) (hY : Y = (brauerPicardClass k C).unit)
    {a : (brauerPicardClass k C).toBimod X ⟶ E.toBimod}
    {b : (brauerPicardClass k C).toBimod Y ⟶ E.toBimod} (ha : HEq a E.unitMap)
    (hb : HEq b E.unitMap) :
    ∃ (c : FinBimodCat.Composite ((brauerPicardClass k C).toBimod X)
        ((brauerPicardClass k C).toBimod Y) ((brauerPicardClass k C).toBimod X))
      (κ : Comparison c a b a), HEq c (FinBimodCat.Composite.leftUnit (FinBimodCat.regular C)) ∧
        HEq κ E.unitComparison := by
  subst hX hY
  obtain rfl := eq_of_heq ha
  obtain rfl := eq_of_heq hb
  exact ⟨_, E.unitComparison, HEq.rfl, HEq.rfl⟩

section Cylinder

variable {J : Type} [Category.{w + 2} J] {deg : ∀ {a b : J}, (a ⟶ b) → G}
  {D : Fin 2 → (brauerPicardClass k C).NerveData J}

/-- Data charted by one extension, normalised at the base object, are the ends of data on the
cylinder constant on the line over it. -/
theorem exists_cylinder_of_normalised
    (hdeg : ∀ {a b c : J} (f : a ⟶ b) (g : b ⟶ c), deg (f ≫ g) = deg f * deg g) {j : J}
    (hD : ∀ i, (D i).IsBasedAt j) (K : ∀ i, E.Chart deg (D i))
    (hK : ∀ i, HEq ((K i).map (𝟙 j)) E.unitMap ∧
      HEq ((K i).cmp (Category.id_comp (𝟙 j))) E.unitComparison) :
    ∃ D₂ : (brauerPicardClass k C).NerveData (J × Fin 2),
      (∀ i, D₂.comap (Prod.sectL J i) = D i) ∧
        (D₂.comap (Prod.sectR j (Fin 2))).IsConstant := by
  classical
  have hex : ∀ (i i' : Fin 2) {a b d : J} {f : a ⟶ b} {g : b ⟶ d} {h : a ⟶ d} (p : f ≫ g = h),
      ∃ (c : FinBimodCat.Composite ((brauerPicardClass k C).toBimod ((D i).obj f))
          ((brauerPicardClass k C).toBimod ((D i').obj g))
          ((brauerPicardClass k C).toBimod ((D i).obj h)))
        (κ : Comparison c ((K i).map f) ((K i').map g) ((K i).map h)),
        (i = i' → HEq c ((D i).comp p) ∧ HEq κ ((K i).cmp p)) ∧
          (a = j → b = j → d = j → HEq f (𝟙 j) → HEq g (𝟙 j) →
            HEq c (FinBimodCat.Composite.leftUnit (FinBimodCat.regular C)) ∧
              HEq κ E.unitComparison) := by
    intro i i' a b d f g h p
    by_cases hi : i = i'
    · subst hi
      refine ⟨(D i).comp p, (K i).cmp p, fun _ => ⟨HEq.rfl, HEq.rfl⟩, ?_⟩
      intro ha hb hd hf hg
      subst ha hb hd
      obtain rfl := eq_of_heq hf
      obtain rfl := eq_of_heq hg
      obtain rfl : 𝟙 _ = h := (Category.id_comp _).symm.trans p
      exact ⟨(hD i).comp_id, (hK i).2⟩
    · by_cases hu : a = j ∧ b = j ∧ d = j ∧ HEq f (𝟙 j) ∧ HEq g (𝟙 j)
      · obtain ⟨ha, hb, hd, hf, hg⟩ := hu
        subst ha hb hd
        obtain rfl := eq_of_heq hf
        obtain rfl := eq_of_heq hg
        obtain rfl : 𝟙 _ = h := (Category.id_comp _).symm.trans p
        obtain ⟨c, κ, hc, hκ⟩ := E.exists_unitComparison_of_heq (hD i).obj_id (hD i').obj_id
          (hK i).1 (hK i').1
        exact ⟨c, κ, fun h => absurd h hi, fun _ _ _ _ _ => ⟨hc, hκ⟩⟩
      · obtain ⟨c, ⟨κ⟩⟩ := exists_composite_comparison_of_essImage
          (show deg f * deg g = deg h by rw [← hdeg, p]) ((K i).map f) ((K i').map g)
          ((K i).map h) ((K i).essImage f) ((K i').essImage g) ((K i).essImage h)
        exact ⟨c, κ, fun h => absurd h hi,
          fun ha hb hd hf hg => absurd ⟨ha, hb, hd, hf, hg⟩ hu⟩
  choose c κ hends hline using @hex
  let deg' : ∀ {a b : J × Fin 2}, (a ⟶ b) → G := fun f => deg f.1
  let L : E.Comparisons (J := J × Fin 2) deg' :=
    { obj := fun {a _} f => (D a.2).obj f.1
      map := fun {a _} f => (K a.2).map f.1
      full := fun {a _} f => (K a.2).full f.1
      faithful := fun {a _} f => (K a.2).faithful f.1
      essImage := fun {a _} f => (K a.2).essImage f.1
      comp := fun {a b _ _ _ _} p => c a.2 b.2 (congrArg Prod.fst p)
      cmp := fun {a b _ _ _ _} p => κ a.2 b.2 (congrArg Prod.fst p) }
  refine ⟨L.data, fun i => ?_, ?_⟩
  · refine BimodClass.NerveData.ext' (D := L.data.comap (Prod.sectL J i)) (D' := D i)
      (fun _ => rfl) (fun p => (hends i i p rfl).1)
      fun {_ _ _ _ _ _ _ _ _ m} p q p' q' => ?_
    have := (K i).full m
    have := (K i).faithful m
    exact (Comparison.assocIso_congr (eq_of_heq (hends i i p rfl).1)
      (eq_of_heq (hends i i p' rfl).1) (eq_of_heq (hends i i q rfl).1)
      (eq_of_heq (hends i i q' rfl).1) (hends i i p rfl).2 (hends i i p' rfl).2
      (hends i i q rfl).2 (hends i i q' rfl).2).trans
      (heq_of_eq ((K i).assoc_eq p q p' q'))
  · refine ⟨fun {a b} f => (hD a).obj_id, fun {a b _ _ _ _} p => ?_,
      fun {a b e d f g l fg gl m} p q p' q' => ?_⟩
    · exact (hline a b (Category.id_comp (𝟙 j)) rfl rfl rfl HEq.rfl HEq.rfl).1
    · have h := fun x y => hline x y (Category.id_comp (𝟙 j)) rfl rfl rfl HEq.rfl HEq.rfl
      exact E.assocIso_heq_of_unitComparison (hD a).obj_id
        ((hD b).obj_id.trans (hD a).obj_id.symm) ((hD e).obj_id.trans (hD a).obj_id.symm) rfl
        ((hD b).obj_id.trans (hD a).obj_id.symm) rfl (hK a).1 (hK b).1 (hK e).1 (hK a).1
        (hK b).1 (hK a).1 (h a b).1 (h a e).1 (h b e).1 (h a b).1 (h a b).2 (h a e).2 (h b e).2
        (h a b).2

end Cylinder

section Loop

variable {G : Type w} [Group G] {E : GradedExtension C G}
  {D₀ D₁ : (brauerPicardClass k C).NerveData (Loop G)}

/-- Based data charted by one extension are the ends of data on the cylinder constant on the line
over the base object. -/
theorem exists_cylinder (h₀ : D₀.IsBasedAt (SingleObj.star _))
    (h₁ : D₁.IsBasedAt (SingleObj.star _)) (K₀ : E.Chart Loop.degree D₀)
    (K₁ : E.Chart Loop.degree D₁) :
    ∃ D₂ : (brauerPicardClass k C).NerveData (Loop G × Fin 2),
      D₂.comap (Prod.sectL (Loop G) 0) = D₀ ∧ D₂.comap (Prod.sectL (Loop G) 1) = D₁ ∧
        (D₂.comap (Prod.sectR (SingleObj.star _) (Fin 2))).IsConstant := by
  have hD : ∀ i, (![D₀, D₁] i).IsBasedAt (SingleObj.star _) := Fin.forall_fin_two.2 ⟨h₀, h₁⟩
  have hK : ∀ i, Nonempty (E.Chart Loop.degree (![D₀, D₁] i)) :=
    Fin.forall_fin_two.2 ⟨⟨K₀⟩, ⟨K₁⟩⟩
  choose K hK' using fun i => Chart.exists_normalised (hD i) (hK i).some
  obtain ⟨D₂, hends, hline⟩ := exists_cylinder_of_normalised
    (deg := fun {_ _} f => Loop.degree f) (fun f g => Loop.degree_comp f g) hD K hK'
  exact ⟨D₂, hends 0, hends 1, hline⟩

end Loop

end GradedExtension

end TensorCat

end
