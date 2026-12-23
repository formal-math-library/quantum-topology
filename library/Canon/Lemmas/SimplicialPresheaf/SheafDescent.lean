import Canon.Lemmas.SimplicialPresheaf.DiscreteSheaf
import Mathlib.CategoryTheory.Sites.IsSheafFor
import Mathlib.CategoryTheory.Limits.Shapes.WidePullbacks

/-!
# Sheaves of sets as discrete ∞-sheaves

A map from the Čech nerve of a presieve to a levelwise discrete presheaf is determined by its
values at the vertices, which form a matching family. So a presheaf of sets that is a sheaf for
every covering presieve is, made levelwise discrete, an ∞-sheaf
(`isInfinitySheaf_disc_of_isSheafFor`).
-/

open CategoryTheory Limits Opposite Simplicial

noncomputable section

universe u

namespace CategoryTheory.DiscretePresheaf

open SimplicialPresheaf Presheaf

variable {C : Type u} [SmallCategory C] {I : Type u} {U : I → C} {V : C} (f : ∀ i, U i ⟶ V)

/-- The map `y W ⟶ ∐ᵢ y (U i)` given by a point of one summand. -/
abbrev pointHom {W : C} (p : Σ i, W ⟶ U i) : yoneda.obj W ⟶ (cechNerveArrow f).left :=
  yoneda.map p.2 ≫ Sigma.ι (fun i => yoneda.obj (U i)) p.1

/-- A point of a summand lies over its composite with the member. -/
theorem pointHom_hom {W : C} (p : Σ i, W ⟶ U i) :
    pointHom f p ≫ (cechNerveArrow f).hom = yoneda.map (p.2 ≫ f p.1) := by
  simp only [pointHom, cechNerveArrow, Arrow.mk_hom, Category.assoc, Functor.map_comp]
  congr 1
  exact Sigma.ι_desc (fun i => yoneda.map (f i)) p.1

/-- The simplex of the Čech nerve over `W` with given vertices over `c : W ⟶ V`. -/
def nerveSimplex {W : C} {n : SimplexCategoryᵒᵖ} (p : Fin (n.unop.len + 1) → Σ i, W ⟶ U i)
    (c : W ⟶ V) (h : ∀ k, (p k).2 ≫ f (p k).1 = c) : ((cechNerve f).obj (op W)).obj n :=
  yonedaEquiv (WidePullback.lift (arrows := fun _ : Fin (n.unop.len + 1) => (cechNerveArrow f).hom)
    (yoneda.map c) (fun k => pointHom f (p k)) fun k => by rw [pointHom_hom, h k])

/-- The augmentation of a simplex is the common composite of its vertices. -/
theorem cechNerveAugmentation_nerveSimplex {W : C} {n : SimplexCategoryᵒᵖ}
    (p : Fin (n.unop.len + 1) → Σ i, W ⟶ U i) (c : W ⟶ V)
    (h : ∀ k, (p k).2 ≫ f (p k).1 = c) :
    ((cechNerveAugmentation f).app (op W)).app n (nerveSimplex f p c h) = c := by
  change (WidePullback.base (fun _ : Fin (n.unop.len + 1) => (cechNerveArrow f).hom)).app (op W)
    (yonedaEquiv _) = c
  refine ((yonedaEquiv_comp _ _).symm.trans
    (congrArg yonedaEquiv (WidePullback.lift_base _ _ _ _))).trans ?_
  exact Category.id_comp c

/-- A simplicial operator reindexes the vertices. -/
theorem map_nerveSimplex {W : C} {n m : SimplexCategoryᵒᵖ} (θ : n ⟶ m)
    (p : Fin (n.unop.len + 1) → Σ i, W ⟶ U i) (c : W ⟶ V)
    (h : ∀ k, (p k).2 ≫ f (p k).1 = c) :
    ((cechNerve f).obj (op W)).map θ (nerveSimplex f p c h) =
      nerveSimplex f (fun k => p (θ.unop.toOrderHom k)) c fun _ => h _ := by
  change ((cechNerveArrow f).cechNerve.map θ).app (op W) (yonedaEquiv _) = _
  rw [← yonedaEquiv_comp, nerveSimplex]
  congr 1
  refine WidePullback.hom_ext _ _ _ (fun k => ?_) ?_
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (WidePullback.lift_π _ _ _ _ k)).trans
      ((WidePullback.lift_π _ _ _ _ _).trans (Eq.symm ?_)))
    exact WidePullback.lift_π _ _ _ _ k
  · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (WidePullback.lift_base _ _ _ _)).trans
      ((WidePullback.lift_base _ _ _ _).trans (WidePullback.lift_base _ _ _ _).symm))

/-- Restriction along `g : W' ⟶ W` precomposes every vertex with `g`. -/
theorem restrict_nerveSimplex {W W' : C} (g : W' ⟶ W) {n : SimplexCategoryᵒᵖ}
    (p : Fin (n.unop.len + 1) → Σ i, W ⟶ U i) (c : W ⟶ V)
    (h : ∀ k, (p k).2 ≫ f (p k).1 = c) :
    ((cechNerve f).map g.op).app n (nerveSimplex f p c h) =
      nerveSimplex f (fun k => ⟨(p k).1, g ≫ (p k).2⟩) (g ≫ c)
        (fun k => by rw [Category.assoc, h k]) := by
  change ((cechNerveArrow f).cechNerve.obj n).map g.op (yonedaEquiv _) = _
  refine (yonedaEquiv_naturality _ g).trans ?_
  rw [nerveSimplex]
  congr 1
  refine WidePullback.hom_ext _ _ _ (fun k => ?_) ?_
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (WidePullback.lift_π _ _ _ _ k)).trans
      (Eq.symm ((WidePullback.lift_π _ _ _ _ k).trans ?_)))
    simp only [pointHom, Functor.map_comp]
    exact Category.assoc _ _ _
  · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (WidePullback.lift_base _ _ _ _)).trans
      ((yoneda.map_comp g c).symm.trans (WidePullback.lift_base _ _ _ _).symm))

/-- Every vertex of the Čech nerve is the simplex of a point of one member. -/
theorem exists_nerveSimplex {W : C} (x : ((cechNerve f).obj (op W)).obj (op ⦋0⦌)) :
    ∃ q : Σ i, W ⟶ U i, x = nerveSimplex f (fun _ => q) (q.2 ≫ f q.1) fun _ => rfl := by
  let hc := isColimitOfPreserves ((evaluation Cᵒᵖ (Type u)).obj (op W))
    (colimit.isColimit (Discrete.functor fun i => yoneda.obj (U i)))
  obtain ⟨⟨i⟩, g, hg⟩ := Types.jointly_surjective_of_isColimit hc
    ((WidePullback.π (fun _ : Fin 1 => (cechNerveArrow f).hom) 0).app (op W) x)
  refine ⟨⟨i, g⟩, yonedaEquiv.symm.injective ?_⟩
  rw [nerveSimplex, Equiv.symm_apply_apply]
  have hπ : ∀ k : Fin 1, yonedaEquiv.symm x ≫
      WidePullback.π (fun _ : Fin 1 => (cechNerveArrow f).hom) k = pointHom f ⟨i, g⟩ := by
    intro k
    rw [Fin.fin_one_eq_zero k]
    apply yonedaEquiv.injective
    refine (yonedaEquiv_comp _ _).trans (Eq.trans ?_ (yonedaEquiv_comp _ _).symm)
    refine Eq.trans (congrArg ((WidePullback.π (fun _ : Fin 1 => (cechNerveArrow f).hom) 0).app
      (op W)) (yonedaEquiv.apply_symm_apply x)) (hg.symm.trans ?_)
    exact congrArg ((Sigma.ι (fun i => yoneda.obj (U i)) i).app (op W))
      (yonedaEquiv_yoneda_map g).symm
  refine WidePullback.hom_ext _ _ _ (fun k => ?_) ?_
  · refine (hπ k).trans (Eq.symm ?_)
    exact WidePullback.lift_π _ _ _ _ k
  · refine Eq.trans ?_ (WidePullback.lift_base _ _ _ _).symm
    rw [← WidePullback.π_arrow (fun _ : Fin 1 => (cechNerveArrow f).hom) 0]
    exact ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ (cechNerveArrow f).hom) (hπ 0))).trans (pointHom_hom f _)

/-- The Čech nerve of a family without members has no simplices. -/
theorem isEmpty_cechNerve [IsEmpty I] (W : Cᵒᵖ) (n : SimplexCategoryᵒᵖ) :
    IsEmpty (((cechNerve f).obj W).obj n) := by
  induction W using Opposite.rec with | _ W => ?_
  exact ⟨fun x => isEmptyElim (exists_nerveSimplex f
    (((cechNerve f).obj (op W)).map (SimplexCategory.const ⦋0⦌ n.unop 0).op x)).choose.1⟩

section Sheaf

variable (Z₀ : Cᵒᵖ ⥤ Type u)

/-- The map out of a levelwise discrete representable with a given value at the identity. -/
def homOfElement (z : Z₀.obj (op V)) :
    ((Functor.const SimplexCategoryᵒᵖ).obj (yoneda.obj V)).flip ⟶ discFunctor Z₀ where
  app X :=
    { app _ := ↾fun g => Z₀.map g.op z
      naturality _ _ _ := rfl }
  naturality X Y h := by
    ext n g
    exact Functor.map_comp_apply Z₀ (Quiver.Hom.op g) h z

/-- Every map out of a levelwise discrete representable has this form. -/
theorem exists_eq_homOfElement
    (φ : ((Functor.const SimplexCategoryᵒᵖ).obj (yoneda.obj V)).flip ⟶ discFunctor Z₀) :
    ∃ z, φ = homOfElement Z₀ z := by
  refine ⟨(φ.app (op V)).app (op ⦋0⦌) (𝟙 V),
    NatTrans.ext <| funext fun X => hom_ext_vertices fun g => ?_⟩
  have h := ConcreteCategory.congr_hom
    (NatTrans.congr_app (φ.naturality (show X.unop ⟶ V from g).op) (op ⦋0⦌)) (𝟙 V)
  exact (congrArg ((φ.app X).app (op ⦋0⦌)) (Category.comp_id g).symm).trans h

variable {Z₀}

/-- The Čech nerve of a presieve for which `Z₀` is a sheaf has the same maps into the discrete
presheaf on `Z₀` as the covered object. -/
theorem bijective_cechNerveAugmentation_comp {S : Presieve V}
    (hS : Presieve.IsSheafFor Z₀ S) : Function.Bijective fun φ :
      ((Functor.const SimplexCategoryᵒᵖ).obj (yoneda.obj V)).flip ⟶ discFunctor Z₀ =>
        cechNerveAugmentation (fun i : S.uncurry => i.1.2) ≫ φ := by
  let e := fun i : S.uncurry => i.1.2
  constructor
  · intro φ ψ h
    obtain ⟨z, rfl⟩ := exists_eq_homOfElement Z₀ φ
    obtain ⟨z', rfl⟩ := exists_eq_homOfElement Z₀ ψ
    refine congrArg (homOfElement Z₀) (hS.isSeparatedFor.ext fun W g hg => ?_)
    let i : S.uncurry := ⟨⟨W, g⟩, hg⟩
    let x := nerveSimplex e (n := op ⦋0⦌) (fun _ => ⟨i, 𝟙 W⟩) g fun _ => Category.id_comp g
    have h' := congrArg (fun χ => (χ.app (op W)).app (op ⦋0⦌) x) h
    have hx := cechNerveAugmentation_nerveSimplex e (n := op ⦋0⦌) (fun _ => ⟨i, 𝟙 W⟩) g
      fun _ => Category.id_comp g
    exact (congrArg (((homOfElement Z₀ z).app (op W)).app (op ⦋0⦌)) hx).symm.trans
      (h'.trans (congrArg (((homOfElement Z₀ z').app (op W)).app (op ⦋0⦌)) hx))
  intro φ
  let val : ∀ i : S.uncurry, Z₀.obj (op i.1.1) := fun i => (φ.app _).app (op ⦋0⦌)
    (nerveSimplex e (fun _ => ⟨i, 𝟙 _⟩) i.1.2 fun _ => Category.id_comp _)
  -- the value of `φ` at a vertex is the value of the member, restricted
  have hval : ∀ {W : C} (q : Σ i : S.uncurry, W ⟶ i.1.1) (c : W ⟶ V) (hc : q.2 ≫ e q.1 = c),
      (φ.app (op W)).app (op ⦋0⦌) (nerveSimplex e (fun _ => q) c fun _ => hc) =
        Z₀.map q.2.op (val q.1) := by
    rintro W ⟨i, g⟩ c rfl
    have h := restrict_nerveSimplex e g (n := op ⦋0⦌) (fun _ => ⟨i, 𝟙 _⟩) i.1.2
      fun _ => Category.id_comp _
    simp only [Category.comp_id] at h
    rw [← h]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (φ.naturality g.op) (op ⦋0⦌)) _
  let fam : Presieve.FamilyOfElements Z₀ S := fun W g hg => val ⟨⟨W, g⟩, hg⟩
  have hfam : fam.Compatible := by
    intro Y₁ Y₂ W g₁ g₂ f₁ f₂ h₁ h₂ hg
    let p : Fin 2 → Σ i : S.uncurry, W ⟶ i.1.1 := ![⟨⟨⟨Y₁, f₁⟩, h₁⟩, g₁⟩, ⟨⟨⟨Y₂, f₂⟩, h₂⟩, g₂⟩]
    have hp : ∀ k, (p k).2 ≫ e (p k).1 = g₁ ≫ f₁ := fun k => by
      fin_cases k
      · rfl
      · exact hg.symm
    have hk : ∀ k : Fin 2, (φ.app (op W)).app (op ⦋1⦌) (nerveSimplex e p (g₁ ≫ f₁) hp) =
        Z₀.map (p k).2.op (val (p k).1) := fun k => by
      refine (app_map (φ.app (op W)) (SimplexCategory.const ⦋0⦌ ⦋1⦌ k).op _).symm.trans ?_
      rw [map_nerveSimplex]
      exact hval (p k) _ (hp k)
    exact (hk 0).symm.trans (hk 1)
  obtain ⟨z, hz, -⟩ := hS fam hfam
  refine ⟨homOfElement Z₀ z, NatTrans.ext <| funext fun X => hom_ext_vertices fun x => ?_⟩
  obtain ⟨X⟩ := X
  obtain ⟨⟨i, g⟩, rfl⟩ := exists_nerveSimplex e x
  refine (congrArg (((homOfElement Z₀ z).app (op X)).app (op ⦋0⦌))
    (cechNerveAugmentation_nerveSimplex e _ _ _)).trans ?_
  rw [hval ⟨i, g⟩]
  change Z₀.map (g ≫ i.1.2).op z = Z₀.map g.op (val i)
  rw [op_comp, Functor.map_comp_apply]
  exact congrArg (Z₀.map g.op) (hz i.1.2 i.2)

/-- A presheaf of sets that is a sheaf for every covering presieve is, made levelwise discrete,
an ∞-sheaf. -/
theorem isInfinitySheaf_disc_of_isSheafFor (K : Precoverage C)
    (h : ∀ (W : C), ∀ S ∈ K.coverings W, Presieve.IsSheafFor Z₀ S) :
    IsInfinitySheaf K (discFunctor Z₀) :=
  isInfinitySheaf_disc K Z₀ fun W S hS => bijective_cechNerveAugmentation_comp (h W S hS)

end Sheaf

end CategoryTheory.DiscretePresheaf

end
