import Canon.AlgebraicTopology.Quasicategory.Comma
import Canon.Lemmas.InfinityCat.NerveSlice
import Canon.Lemmas.InfinityCat.NerveAssociated
import Canon.Lemmas.SSet.ColimitCoconeNerveCat
import Canon.Lemmas.SSet.CommaNerveCat
import Mathlib.CategoryTheory.Functor.KanExtension.Dense

/-!
# Strong generation by a functor of categories

For a functor `G : C ⥤ D` and an object `d` of `D`, the comma object `nerve G ↓ d` is glued from
the morphisms `G c ⟶ d`: a map to it is a map to the nerve of `C` with such a morphism at every
vertex, natural along the edges.  Its arrows form a cocone under the projection to `nerve D`
with apex `d`, and this cocone is a colimit cocone exactly when `G` is dense at `d`.

## Main results

* `SSet.DensityNerve.exists_canonical_isColimitCocone_iff`: that equivalence.
-/

universe v u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial
  Opposite InfinityCat SSet.InitialVertex

namespace SSet.DensityNerve

variable {C D : Type (max u v)} [Category.{v} C] [Category.{v} D] (G : C ⥤ D) (d : D)

/-- The point `d` of the nerve of `D`. -/
noncomputable abbrev point : (Δ[0] : SSet.{max u v}) ⟶ nerve D :=
  const (nerveEquiv.symm d)

/-- The comma object of the nerve of `G` and the point `d`. -/
noncomputable abbrev arrows : SSet.{max u v} :=
  comma (nerveMap G) (point d)

/-- The projection of the comma object to the nerve of `C`. -/
noncomputable abbrev base : arrows G d ⟶ nerve C :=
  comma.toProd _ _ ≫ fst _ _

/-- The arrows of the comma object, as one homotopy. -/
noncomputable def cylinder : arrows G d ⊗ Δ[1] ⟶ nerve D :=
  (β_ _ _).hom ≫ uncurry (comma.toArrow _ _)

/-- The two ends of the arrows. -/
theorem whiskerRight_uncurry_toArrow (i : Fin 2) :
    (const (stdSimplex.obj₀Equiv.symm i) : (Δ[0] : SSet.{max u v}) ⟶ Δ[1]) ▷ arrows G d ≫
      uncurry (comma.toArrow _ _) =
      snd _ _ ≫ if i = 0 then base G d ≫ nerveMap G else const (nerveEquiv.symm d) := by
  have h := pullback.condition (f := lift ((nerve D).evVertex 0) ((nerve D).evVertex 1))
    (g := (nerveMap G ≫ (nerve D).toEHomStdSimplexZero) ⊗ₘ
      (point d ≫ (nerve D).toEHomStdSimplexZero))
  have key : ∀ (j : Fin 2) (g : arrows G d ⟶ nerve D),
      comma.toArrow _ _ ≫ (nerve D).evVertex j = g ≫ (nerve D).toEHomStdSimplexZero →
      (const (stdSimplex.obj₀Equiv.symm j) : (Δ[0] : SSet.{max u v}) ⟶ Δ[1]) ▷ arrows G d ≫
        uncurry (comma.toArrow _ _) = snd _ _ ≫ g := by
    intro j g hg
    conv_lhs at hg => rw [← curry_uncurry (comma.toArrow (nerveMap G) (point d))]
    erw [curry_comp_eHomWhiskerRight] at hg
    rw [comp_toEHomStdSimplexZero] at hg
    exact curry_injective hg
  fin_cases i
  · simp only [Fin.zero_eta, ↓reduceIte]
    have h0 := h =≫ fst _ _
    simp only [Category.assoc, lift_fst, tensorHom_fst] at h0
    exact key 0 _ (h0.trans (by simp only [base, Category.assoc]; rfl))
  · have h1 := h =≫ snd _ _
    simp only [Category.assoc, lift_snd, tensorHom_snd] at h1
    exact key 1 _ (h1.trans (by
      erw [← Category.assoc, ← Category.assoc, comp_const]))

/-- The arrows start in the diagram. -/
theorem ι₀_cylinder : ι₀ ≫ cylinder G d = base G d ≫ nerveMap G := by
  have e : ι₀ ≫ (β_ (arrows G d) (Δ[1] : SSet.{max u v})).hom =
      lift (stdSimplex.isTerminalObj₀.from _) (𝟙 _) ≫
        (const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{max u v}) ⟶ Δ[1]) ▷ _ :=
    by ext n y <;> rfl
  rw [cylinder, reassoc_of% e, whiskerRight_uncurry_toArrow]
  simp

/-- The arrows end at `d`. -/
theorem ι₁_cylinder : ι₁ ≫ cylinder G d = const (nerveEquiv.symm d) := by
  have e : ι₁ ≫ (β_ (arrows G d) (Δ[1] : SSet.{max u v})).hom =
      lift (stdSimplex.isTerminalObj₀.from _) (𝟙 _) ≫
        (const (stdSimplex.obj₀Equiv.symm 1) : (Δ[0] : SSet.{max u v}) ⟶ Δ[1]) ▷ _ :=
    by ext n y <;> rfl
  rw [cylinder, reassoc_of% e, whiskerRight_uncurry_toArrow]
  simp

/-- Two maps to the comma object over the same map to the nerve of `C` are equal when they have
the same edge at every vertex. -/
theorem hom_ext {W : SSet.{max u v}} {L L' : W ⟶ arrows G d}
    (hb : L ≫ base G d = L' ≫ base G d)
    (he : ∀ w, (cylinder G d).app _
        ((((arrows G d).σ 0 (L.app _ w)), yonedaEquiv (𝟙 (Δ[1] : SSet.{max u v}))) :
          (arrows G d ⊗ Δ[1]) _⦋1⦌) =
      (cylinder G d).app _
        ((((arrows G d).σ 0 (L'.app _ w)), yonedaEquiv (𝟙 (Δ[1] : SSet.{max u v}))) :
          (arrows G d ⊗ Δ[1]) _⦋1⦌)) :
    L = L' := by
  refine pullback.hom_ext ?_ (CartesianMonoidalCategory.hom_ext _ _
    ((Category.assoc _ _ _).trans (hb.trans (Category.assoc _ _ _).symm))
    (stdSimplex.isTerminalObj₀.hom_ext _ _))
  refine uncurry_injective ?_
  have key : (L ▷ Δ[1]) ≫ cylinder G d = (L' ▷ Δ[1]) ≫ cylinder G d := by
    refine cylinder_hom_ext ?_ ?_ fun w => ?_
    · rw [ι₀_comp_assoc, ι₀_comp_assoc, ι₀_cylinder]
      exact (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ nerveMap G) hb).trans (Category.assoc _ _ _))
    · rw [ι₁_comp_assoc, ι₁_comp_assoc, ι₁_cylinder]
      exact (comp_const _ _).trans (comp_const _ _).symm
    · have e : ∀ M : W ⟶ arrows G d, (M ▷ Δ[1]).app _
          ((W.σ 0 w, yonedaEquiv (𝟙 (Δ[1] : SSet.{max u v}))) : (W ⊗ Δ[1]) _⦋1⦌) =
            ((arrows G d).σ 0 (M.app _ w), yonedaEquiv (𝟙 Δ[1])) := fun M =>
        Prod.ext (σ_naturality_apply M (n := 0) 0 w) rfl
      exact (congrArg ((cylinder G d).app _) (e L)).trans
        ((he w).trans (congrArg ((cylinder G d).app _) (e L')).symm)
  rw [cylinder, ← Category.assoc, ← Category.assoc, BraidedCategory.braiding_naturality_left,
    BraidedCategory.braiding_naturality_left, Category.assoc, Category.assoc,
    cancel_epi] at key
  erw [← uncurry_natural_left, ← uncurry_natural_left] at key
  exact key

/-- The morphisms to `d` of the objects of the comma category, as a natural transformation. -/
def canonicalTransformation :
    CostructuredArrow.proj G d ⋙ G ⟶ (Functor.const (CostructuredArrow G d)).obj d where
  app o := o.hom
  naturality _ _ g := (CostructuredArrow.w g).trans (Category.comp_id _).symm

/-- The cocone of the morphisms to `d`. -/
def canonicalCocone : Cocone (CostructuredArrow.proj G d ⋙ G) :=
  ⟨d, canonicalTransformation G d⟩

/-- `G` is dense at `d` exactly when the cocone of the morphisms to `d` is a colimit. -/
theorem isDenseAt_iff : G.isDenseAt d ↔ Nonempty (IsColimit (canonicalCocone G d)) := by
  have e : (Functor.LeftExtension.mk (𝟭 D) G.rightUnitor.inv).coconeAt d ≅ canonicalCocone G d :=
    Cocone.ext (Iso.refl _) fun o =>
      (Category.comp_id _).trans (Category.id_comp _)
  exact ⟨fun ⟨h⟩ => ⟨IsColimit.ofIsoColimit h e⟩,
    fun ⟨h⟩ => ⟨IsColimit.ofIsoColimit h e.symm⟩⟩

/-- The nerve of the comma category maps to the comma object, over the nerve of `C` and with the
canonical morphisms as its arrows. -/
theorem exists_lift : ∃ L : nerve (CostructuredArrow G d) ⟶ arrows G d,
    L ≫ base G d = nerveMap (CostructuredArrow.proj G d) ∧
      ∀ o : CostructuredArrow G d, (cylinder G d).app _
        ((((arrows G d).σ 0 (L.app _ (nerveEquiv.symm o))),
          yonedaEquiv (𝟙 (Δ[1] : SSet.{max u v}))) : (arrows G d ⊗ Δ[1]) _⦋1⦌) =
        ComposableArrows.mk₁ o.hom := by
  let W : SSet.{max u v} := nerve (CostructuredArrow G d)
  let θ := canonicalTransformation G d
  let H : W ⊗ Δ[1] ⟶ nerve D := InfinityCat.nerveHomotopy θ
  have hH₀ : ι₀ ≫ H = nerveMap (CostructuredArrow.proj G d) ≫ nerveMap G :=
    InfinityCat.ι₀_nerveHomotopy θ
  have hH₁ : ι₁ ≫ H = const (nerveEquiv.symm d) :=
    (InfinityCat.ι₁_nerveHomotopy θ).trans (nerveMap_const d)
  have hends : ∀ i : Fin 2,
      (const (stdSimplex.obj₀Equiv.symm i) : (Δ[0] : SSet.{max u v}) ⟶ Δ[1]) ▷ W ≫
        (β_ _ _).hom ≫ H = snd _ _ ≫ if i = 0
          then nerveMap (CostructuredArrow.proj G d) ≫ nerveMap G
          else const (nerveEquiv.symm d) := by
    intro i
    fin_cases i
    · have e : (const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{max u v}) ⟶ Δ[1]) ▷ W ≫
          (β_ _ _).hom = snd _ _ ≫ ι₀ :=
        CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)
      exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ H) e).trans
        ((Category.assoc _ _ _).trans (congrArg (snd _ _ ≫ ·) hH₀)))
    · have e : (const (stdSimplex.obj₀Equiv.symm 1) : (Δ[0] : SSet.{max u v}) ⟶ Δ[1]) ▷ W ≫
          (β_ _ _).hom = snd _ _ ≫ ι₁ :=
        CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)
      exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ H) e).trans
        ((Category.assoc _ _ _).trans (congrArg (snd _ _ ≫ ·) hH₁)))
  let L : W ⟶ arrows G d :=
    pullback.lift (curry ((β_ _ _).hom ≫ H))
      (lift (nerveMap (CostructuredArrow.proj G d)) (stdSimplex.isTerminalObj₀.from W)) (by
      apply CartesianMonoidalCategory.hom_ext
      · simp only [Category.assoc, tensorHom_fst, lift_fst_assoc]
        erw [curry_comp_eHomWhiskerRight, ← Category.assoc, hends 0]
        erw [comp_toEHomStdSimplexZero, ← curry_natural_left, whiskerLeft_snd_assoc]
        rfl
      · simp only [Category.assoc, tensorHom_snd, lift_snd_assoc]
        erw [curry_comp_eHomWhiskerRight, ← Category.assoc, hends 1, ← Category.assoc]
        erw [comp_const, comp_toEHomStdSimplexZero]
        rfl)
  have hL : (L ▷ Δ[1]) ≫ cylinder G d = H := by
    rw [cylinder, ← Category.assoc, BraidedCategory.braiding_naturality_left, Category.assoc]
    erw [← uncurry_natural_left, pullback.lift_fst, uncurry_curry,
      SymmetricCategory.symmetry_assoc]
  refine ⟨L, ?_, fun o => ?_⟩
  · change L ≫ comma.toProd _ _ ≫ fst _ _ = _
    erw [reassoc_of% (pullback.lift_snd _ _ _)]
    exact lift_fst _ _
  · have e : (L ▷ Δ[1]).app _
        ((W.σ 0 (nerveEquiv.symm o), yonedaEquiv (𝟙 (Δ[1] : SSet.{max u v}))) :
          (W ⊗ Δ[1]) _⦋1⦌) =
        ((arrows G d).σ 0 (L.app _ (nerveEquiv.symm o)), yonedaEquiv (𝟙 Δ[1])) :=
      Prod.ext (σ_naturality_apply L (n := 0) 0 _) rfl
    refine ((congrArg ((cylinder G d).app _) e).symm.trans
      (congrArg (fun χ : W ⊗ Δ[1] ⟶ nerve D => χ.app (op ⦋1⦌) _) hL)).trans ?_
    exact (component_eq_app_σ (InfinityCat.nerveHomotopy θ) _).symm.trans
      (InfinityCat.component_nerveHomotopy θ o)

/-- An object of the comma category is determined by its source and its morphism, as an
arrow. -/
theorem mk_eq {x : C} (α : G.obj x ⟶ d) (o : CostructuredArrow G d) (hx : x = o.left)
    (hA : Arrow.mk α = Arrow.mk o.hom) : CostructuredArrow.mk α = o := by
  obtain ⟨y, ⟨⟨⟩⟩, g⟩ := o
  subst hx
  obtain rfl : α = g := (Arrow.mk_inj _ _).1 hA
  rfl

/-- A square with two sides changed by equalities of objects commutes. -/
theorem comp_eqToHom_eq {A A' B B' b : D} {g : A ⟶ B} {x : A' ⟶ b} {y : B' ⟶ b} {φ : A' ⟶ B'}
    (p : A = A') (q : B = B') (hφ : φ = eqToHom p.symm ≫ g ≫ eqToHom q) (h : φ ≫ y = x) :
    g ≫ eqToHom q ≫ y = (eqToHom p ≫ x) ≫ 𝟙 b := by
  subst p q
  simp [← h, hφ]

/-- A functor `G` is dense at `d` exactly when the comma object of the nerve of `G` and the point
`d` has a colimit cocone with apex `d` whose legs are its arrows. -/
theorem exists_canonical_isColimitCocone_iff :
    (∃ c : (coconeSpace (base G d ≫ nerveMap G)) _⦋0⦌,
      coconeApex c = nerveEquiv.symm d ∧
        coconeLegs c = yonedaEquiv (curry (fst _ Δ[0] ≫ comma.toArrow (nerveMap G) (point d))) ∧
        IsColimitCocone c) ↔ G.isDenseAt d := by
  obtain ⟨c₀, hc₀, hx₀⟩ := exists_coconeCylinder_eq (p := base G d ≫ nerveMap G) (cylinder G d)
    (nerveEquiv.symm d) (ι₀_cylinder G d) (ι₁_cylinder G d)
  have hlegs : coconeLegs c₀ =
      yonedaEquiv (curry (fst _ Δ[0] ≫ comma.toArrow (nerveMap G) (point d))) := by
    apply yonedaEquiv.symm.injective
    rw [Equiv.symm_apply_apply]
    refine (yonedaEquiv_symm_comp c₀ (pullback.fst _ _)).symm.trans ?_
    refine uncurry_injective (uncurry_injective ?_)
    have hid : (Δ[1] ◁ fst (arrows G d) Δ[0] ≫ (β_ _ _).hom) ≫
        lift (snd (arrows G d) Δ[1]) (lift (fst (arrows G d) Δ[1])
          (const (stdSimplex.obj₀Equiv.symm 0) :
            arrows G d ⊗ Δ[1] ⟶ (Δ[0] : SSet.{max u v}))) = 𝟙 _ :=
      CartesianMonoidalCategory.hom_ext _ _ (NatTrans.ext (funext fun _ => rfl))
        (CartesianMonoidalCategory.hom_ext _ _ (NatTrans.ext (funext fun _ => rfl))
          (stdSimplex.isTerminalObj₀.hom_ext _ _))
    refine (Category.id_comp _).symm.trans ((congrArg (· ≫ _) hid.symm).trans
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hc₀).trans ?_)))
    refine Eq.trans ?_ (congrArg uncurry (uncurry_curry _)).symm
    rw [cylinder, Category.assoc, SymmetricCategory.symmetry_assoc]
    exact (uncurry_natural_left _ _).symm
  have hiff : (∃ c : (coconeSpace (base G d ≫ nerveMap G)) _⦋0⦌,
      coconeApex c = nerveEquiv.symm d ∧
        coconeLegs c = yonedaEquiv (curry (fst _ Δ[0] ≫ comma.toArrow (nerveMap G) (point d))) ∧
        IsColimitCocone c) ↔ IsColimitCocone c₀ :=
    ⟨fun ⟨c, h₁, h₂, h₃⟩ =>
      coconeSpace_vertex_ext (h₂.trans hlegs.symm) (h₁.trans hx₀.symm) ▸ h₃,
    fun h => ⟨c₀, hx₀, hlegs, h⟩⟩
  rw [hiff, isColimitCocone_nerve_iff_infinityCat, hc₀, hx₀, isDenseAt_iff]
  obtain ⟨a, α, ha, hα, hcomp⟩ :=
    exists_legs_of_cocone (cylinder G d) (ι₀_cylinder G d) _ (ι₁_cylinder G d)
  obtain rfl := nerveEquiv.symm.injective ha
  rw [isColimitCocone_nerve_iff_of_legs (cylinder G d) (ι₀_cylinder G d) (ι₁_cylinder G d) hα]
  let obj : ∀ _ : (arrows G d) _⦋0⦌, CostructuredArrow G d := fun k =>
    CostructuredArrow.mk (Y := nerveEquiv ((base G d).app _ k)) (α k)
  obtain ⟨L, hL, hLα⟩ := exists_lift G d
  let vert : CostructuredArrow G d → (arrows G d) _⦋0⦌ := fun o =>
    L.app _ (nerveEquiv.symm o)
  have hbase : ∀ o, (base G d).app _ (vert o) = nerveEquiv.symm o.left := fun o =>
    (congrArg (fun χ : nerve (CostructuredArrow G d) ⟶ nerve C =>
      χ.app (op ⦋0⦌) (nerveEquiv.symm o)) hL).trans (ComposableArrows.ext₀ rfl)
  have obj_vert : ∀ o, obj (vert o) = o := fun o =>
    mk_eq G d _ o ((congrArg nerveEquiv (hbase o)).trans (Equiv.apply_symm_apply _ _))
      (congrArg (fun A : ComposableArrows D 1 => Arrow.mk (A.map' 0 1))
        ((hα (vert o)).symm.trans (hLα o)))
  have vert_obj : ∀ k, vert (obj k) = k := by
    intro k
    have h := hom_ext G d (W := Δ[0]) (L := const (vert (obj k))) (L' := const k) ?_ ?_
    · have h' := congrArg yonedaEquiv h
      rwa [yonedaEquiv_const, yonedaEquiv_const] at h'
    · rw [const_comp, const_comp]
      exact congrArg const ((hbase (obj k)).trans (nerveEquiv.symm_apply_apply _))
    · intro w
      rw [InitialVertex.const_app_zero, InitialVertex.const_app_zero]
      exact (hLα (obj k)).trans (hα k).symm
  have transport : ∀ {b : D} (s : ∀ k : (arrows G d) _⦋0⦌,
      nerveEquiv ((base G d ≫ nerveMap G).app _ k) ⟶ b) {k k' : (arrows G d) _⦋0⦌} (_ : k = k')
      (e : G.obj (obj k).left = G.obj (obj k').left), s k = eqToHom e ≫ s k' := by
    rintro b s k _ rfl e
    exact (Category.id_comp _).symm
  constructor
  · intro h
    refine ⟨IsColimit.ofExistsUnique fun s => ?_⟩
    have hcompat : ∀ {k k' : (arrows G d) _⦋0⦌} (e : Edge k k'),
        nerve.homEquiv (e.map (base G d ≫ nerveMap G)) ≫ s.ι.app (obj k') = s.ι.app (obj k) := by
      intro k k' e
      have hG : nerve.homEquiv (e.map (base G d ≫ nerveMap G)) =
          G.map (nerve.homEquiv (e.map (base G d))) :=
        homEquiv_map_comp_nerveMap (base G d) G e
      let φ : obj k ⟶ obj k' := CostructuredArrow.homMk (nerve.homEquiv (e.map (base G d)))
        ((congrArg (· ≫ α k') hG.symm).trans (hcomp e))
      exact (congrArg (· ≫ s.ι.app (obj k')) hG).trans (s.w φ)
    obtain ⟨f, hf, huniq⟩ := h s.pt (fun k => s.ι.app (obj k)) hcompat
    refine ⟨f, fun o => ?_, fun f' hf' => huniq f' fun k => hf' (obj k)⟩
    rw [← obj_vert o]
    exact hf (vert o)
  · rintro ⟨hc⟩ b β hβ
    let s : Cocone (CostructuredArrow.proj G d ⋙ G) :=
      { pt := b
        ι :=
          { app := fun o => eqToHom (congrArg (fun o' : CostructuredArrow G d => G.obj o'.left)
                (obj_vert o)).symm ≫ β (vert o)
            naturality := fun o o' g => by
              let e := (nerve.edgeMk g).map L
              have h1 : ComposableArrows.mk₁ (nerve.homEquiv (e.map (base G d ≫ nerveMap G))) =
                  ComposableArrows.mk₁ (G.map g.left) :=
                (mk₁_homEquiv_map _ e).trans
                  ((congrArg (fun χ : nerve (CostructuredArrow G d) ⟶ nerve D =>
                    χ.app (op ⦋1⦌) (nerve.edgeMk g).edge)
                      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ nerveMap G) hL))).trans
                    (nerveMap_app_mk₁ (CostructuredArrow.proj G d ⋙ G) g))
              have h2 : Arrow.mk (nerve.homEquiv (e.map (base G d ≫ nerveMap G))) =
                  Arrow.mk (G.map g.left) :=
                congrArg (fun A : ComposableArrows D 1 => Arrow.mk (A.map' 0 1)) h1
              obtain ⟨e₁, e₂, he⟩ := (Arrow.mk_eq_mk_iff _ _).1 h2
              exact comp_eqToHom_eq e₁.symm e₂.symm he (hβ e) } }
    have key : ∀ k, s.ι.app (obj k) = β k := fun k =>
      (transport β (vert_obj k).symm _).symm
    refine ⟨hc.desc s, fun k => (hc.fac s (obj k)).trans (key k), fun f hf => ?_⟩
    refine hc.hom_ext fun o => ?_
    rw [hc.fac, ← obj_vert o, key]
    exact hf (vert o)

end SSet.DensityNerve
