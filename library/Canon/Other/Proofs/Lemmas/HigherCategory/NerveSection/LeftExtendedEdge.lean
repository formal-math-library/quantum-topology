import Canon.Other.Proofs.Lemmas.HigherCategory.Nerve.Contraction
import Canon.Other.Proofs.Lemmas.HigherCategory.NerveSection.LeftExtended
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.ColimitInvariance
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.ColimitUniqueness
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.ConstantCylinder
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.HomotopyFinal
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.PrismHomotopy

/-!
# Values of a left extended section along an arrow

The values of a left extended section are colimits over any category mapping finally to the
objects over them. If the values at the ends of an arrow are colimits of diagrams which agree up
to arrows sent to equivalences, the value at the arrow is an equivalence.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite Simplicial Limits

universe u

namespace Canon.NerveSection

variable {I D D₀ A : Type} [SmallCategory I] [SmallCategory D] [SmallCategory D₀]
  [SmallCategory A] {G : D ⥤ I} {F : I ⥤ SSet.{u}}

/-- The arrows to `d`, pushed to an object `c` along an arrow out of the base of `d`. -/
def sliceTransform {d : D} {c : I} (h : G.obj d ⟶ c) :
    Over.forget d ⋙ G ⟶ (Functor.const (Over d)).obj c where
  app x := G.map x.hom ≫ h
  naturality _ _ f := ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ h)
    ((G.map_comp _ _).symm.trans (congrArg G.map (Over.w f))))).trans (Category.comp_id _).symm

/-- The values of a section at the arrows to `d`, pushed to `c`. -/
def slicePush (t : NerveSection (nerveMap G) F) {d : D} {c : I} (h : G.obj d ⟶ c) :
    SSet.uliftFunctor.{u, 0}.obj (nerve (Over d)) ⟶ F.obj c :=
  pushforwardNerve (G := Over.forget d ⋙ G) (t.pullback (nerveMap (Over.forget d)))
    (sliceTransform h)

/-- The pushed value at an arrow over `d`. -/
theorem slicePush_mk₁ (t : NerveSection (nerveMap G) F) {d : D} {c : I} (h : G.obj d ⟶ c)
    {x y : Over d} (u : x ⟶ y) :
    (t.slicePush h).app (op ⦋1⦌) ⟨ComposableArrows.mk₁ u⟩ =
      (F.map (G.map y.hom ≫ h)).app (op ⦋1⦌)
        (t.app (m := op ⦋1⦌) (ComposableArrows.mk₁ u.left)) := by
  have key : ∀ (a a' : ComposableArrows D 1), a = a' →
      ∀ (v : G.obj a.right ⟶ c) (v' : G.obj a'.right ⟶ c), HEq v v' →
      (F.map v).app (op ⦋1⦌) (t.app (m := op ⦋1⦌) a) =
        (F.map v').app (op ⦋1⦌) (t.app (m := op ⦋1⦌) a') := by
    rintro a _ rfl v v' h
    rw [eq_of_heq h]
  exact key (ComposableArrows.mk₁ u ⋙ Over.forget d) (ComposableArrows.mk₁ u.left)
    (ComposableArrows.ext₁ rfl rfl (by show u.left = 𝟙 _ ≫ u.left ≫ 𝟙 _; simp)) _ _ HEq.rfl

/-- Pushing the values at the arrows to `d` along `f : d ⟶ d'` gives those at the composed
arrows. -/
theorem map_slicePush (t : NerveSection (nerveMap G) F) {d d' : D} (f : d ⟶ d') {c : I}
    (h : G.obj d' ⟶ c) :
    SSet.uliftFunctor.{u, 0}.map (nerveMap (Over.map f)) ≫ t.slicePush h =
      t.slicePush (G.map f ≫ h) := by
  refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun σ ↦ ?_
  refine congrArg (fun v ↦ (F.map v).app m (t.app (σ.down ⋙ Over.forget d))) ?_
  show G.map (σ.down.right.hom ≫ f) ≫ h = G.map σ.down.right.hom ≫ G.map f ≫ h
  rw [G.map_comp, Category.assoc]

/-- The faces of a triangle, along a map out of a nerve. -/
theorem δ_app_mk₂ {E : Type} [SmallCategory E] {Y : SSet.{u}}
    (P : SSet.uliftFunctor.{u, 0}.obj (nerve E) ⟶ Y) {x y z : E} (u : x ⟶ y) (v : y ⟶ z) :
    Y.δ 2 (P.app (op ⦋2⦌) ⟨ComposableArrows.mk₂ u v⟩) =
        P.app (op ⦋1⦌) ⟨ComposableArrows.mk₁ u⟩ ∧
      Y.δ 0 (P.app (op ⦋2⦌) ⟨ComposableArrows.mk₂ u v⟩) =
        P.app (op ⦋1⦌) ⟨ComposableArrows.mk₁ v⟩ ∧
      Y.δ 1 (P.app (op ⦋2⦌) ⟨ComposableArrows.mk₂ u v⟩) =
        P.app (op ⦋1⦌) ⟨ComposableArrows.mk₁ (u ≫ v)⟩ :=
  ⟨(SSet.δ_naturality_apply P 2 _).symm.trans
      (congrArg (P.app (op ⦋1⦌)) (ULift.ext _ _ (nerve.δ₂_mk₂_eq u v))),
    (SSet.δ_naturality_apply P 0 _).symm.trans
      (congrArg (P.app (op ⦋1⦌)) (ULift.ext _ _ (nerve.δ₀_mk₂_eq u v))),
    (SSet.δ_naturality_apply P 1 _).symm.trans
      (congrArg (P.app (op ⦋1⦌)) (ULift.ext _ _ (nerve.δ₁_mk₂_eq u v)))⟩

/-- The prism on the objects of `D₀` over `d`, among the arrows to `d`. -/
noncomputable def commaSlice (j : D₀ ⥤ D) (d : D) : Fin 2 × CostructuredArrow j d ⥤ Over d :=
  Functor.uncurry.obj (ComposableArrows.mk₁
    ({ app := fun _ ↦ Over.mkIdTerminal.from _
       naturality := fun _ _ _ ↦ Over.mkIdTerminal.hom_ext _ _ } :
      CostructuredArrow.toOver j d ⟶ (Functor.const _).obj (Over.mk (𝟙 d))))

theorem commaSlice_comp_forget (j : D₀ ⥤ D) (d : D) :
    commaSlice j d ⋙ Over.forget d = commaProj j d := by
  refine CategoryTheory.Functor.hext (fun x ↦ ?_) ?_
  · obtain ⟨i, x⟩ := x
    match i with
    | 0 => rfl
    | 1 => rfl
  · rintro ⟨i, x⟩ ⟨l, y⟩ ⟨h, f⟩
    match i, l with
    | 0, 0 => rfl
    | 0, 1 => exact heq_of_eq (congrArg (· ≫ 𝟙 d) ((Category.comp_id _).symm.trans
        (Over.w (Over.mkIdTerminal.from ((CostructuredArrow.toOver j d).obj x)))))
    | 1, 0 => exact absurd (leOfHom h : (1 : Fin 2) ≤ 0) (by decide)
    | 1, 1 => rfl

/-- The cylinder of the values at the objects over `d` given by a functor, pushed to `c`. -/
noncomputable def sliceCylinder (t : NerveSection (nerveMap G) F) {j : D₀ ⥤ D} {d : D} {c : I}
    (h : G.obj d ⟶ c) (Φ : A ⥤ CostructuredArrow j d) :
    SSet.uliftFunctor.{u, 0}.obj (nerve A) ⊗ Δ[1] ⟶ F.obj c :=
  nerveCylinder A ≫
    SSet.uliftFunctor.{u, 0}.map (nerveMap ((𝟭 (Fin 2)).prod Φ ⋙ commaSlice j d)) ≫ t.slicePush h

variable {t : NerveSection (nerveMap G) F} {j : D₀ ⥤ D}

/-- A left extended section has as value at `d` the colimit over any category mapping finally to
the objects over `d`. -/
theorem IsLeftExtended.isColimitCylinder_slice (ht : t.IsLeftExtended j) {d : D} {c : I}
    [SSet.Quasicategory (F.obj c)] (h : G.obj d ⟶ c) (Φ : A ⥤ CostructuredArrow j d)
    (hΦ : ∀ l, IsWeakEquivalence (terminal.from (nerve (StructuredArrow l Φ)))) :
    SSet.IsColimitCylinder (t.sliceCylinder h Φ)
      ((F.map h).app _ (t.app (m := op ⦋0⦌) (ComposableArrows.mk₀ d))) := by
  let K := CostructuredArrow j d
  let α : CostructuredArrow.proj j d ⋙ j ⟶ (Functor.const K).obj d :=
    { app := fun x ↦ x.hom
      naturality := fun _ _ f ↦ (CostructuredArrow.w f).trans (Category.comp_id _).symm }
  let γ : commaProj j d ⟶ (Functor.const (Fin 2 × K)).obj d := mk₁ToConst α
  let β : commaProj j d ⋙ G ⟶ (Functor.const (Fin 2 × K)).obj c :=
    { app := fun x ↦ G.map (γ.app x) ≫ h
      naturality := fun x y f ↦ ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ h)
        ((G.map_comp _ _).symm.trans (congrArg G.map ((γ.naturality f).trans
          (Category.comp_id _)))))).trans (Category.comp_id _).symm }
  have hβ : ∀ x : K, HEq (β.app (1, x)) h := fun x ↦
    heq_of_eq ((congrArg (· ≫ h) (G.map_id d)).trans (Category.id_comp h))
  obtain ⟨H, hH, hz⟩ := ht d c h β hβ
  have hc : SSet.IsColimitCylinder H.h _ := ⟨_, H, rfl, hz⟩
  have hp := hc.precomp (SSet.uliftFunctor.{u, 0}.map (nerveMap Φ))
    fun H H' ↦ SSet.coconeSpace_o.isColimitCocone_reindex_final _ hΦ H H'
  convert hp using 1
  rw [hH]
  refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun ⟨σ, e⟩ ↦ ?_
  let x : ComposableArrows (Fin 2 × K) m.unop.len :=
    Functor.prod' (SimplexCategory.toCat.map (SSet.stdSimplex.objEquiv e)).toFunctor
      (σ.down ⋙ Φ)
  have key : ∀ (y y' : ComposableArrows D m.unop.len), y = y' →
      ∀ (a : G.obj y.right ⟶ c) (a' : G.obj y'.right ⟶ c),
      HEq a a' → (F.map a).app m (t.app y) = (F.map a').app m (t.app y') := by
    rintro y _ rfl a a' h
    rw [eq_of_heq h]
  refine key (x ⋙ commaSlice j d ⋙ Over.forget d) (x ⋙ commaProj j d)
    (congrArg (x ⋙ ·) (commaSlice_comp_forget j d)) _ _ ?_
  show HEq (G.map ((commaSlice j d).obj x.right).hom ≫ h) (G.map (γ.app x.right) ≫ h)
  generalize x.right = p
  obtain ⟨i, X⟩ := p
  match i with
  | 0 => rfl
  | 1 => rfl

/-- A colimit cylinder over `d` restricts to one along a final functor. -/
theorem isColimitCylinder_sliceCylinder_precomp {d : D} {c : I} [SSet.Quasicategory (F.obj c)]
    {h : G.obj d ⟶ c} {Φ : A ⥤ CostructuredArrow j d} {z : (F.obj c) _⦋0⦌}
    (hk : SSet.IsColimitCylinder (t.sliceCylinder h Φ) z) {B : Type} [SmallCategory B] (Ψ : B ⥤ A)
    (hΨ : ∀ l, IsWeakEquivalence (terminal.from (nerve (StructuredArrow l Ψ)))) :
    SSet.IsColimitCylinder (t.sliceCylinder h (Ψ ⋙ Φ)) z :=
  hk.precomp (SSet.uliftFunctor.{u, 0}.map (nerveMap Ψ))
    fun H H' ↦ SSet.coconeSpace_o.isColimitCocone_reindex_final _ hΨ H H'

/-- If the values at `d` and at `d'` are colimits of diagrams on one category which agree up to
arrows sent to equivalences, compatibly with `f`, then the value at `f` is an equivalence. -/
theorem isEquivalenceEdge_of_isColimitCylinder {d d' : D} (f : d ⟶ d') {c : I}
    [SSet.Quasicategory (F.obj c)] (h : G.obj d' ⟶ c)
    (Φ : A ⥤ CostructuredArrow j d)
    (hk₁ : SSet.IsColimitCylinder (t.sliceCylinder (G.map f ≫ h) Φ)
      ((F.map (G.map f ≫ h)).app _ (t.app (m := op ⦋0⦌) (ComposableArrows.mk₀ d))))
    (Ψ : A ⥤ CostructuredArrow j d')
    (hk : SSet.IsColimitCylinder (t.sliceCylinder h Ψ)
      ((F.map h).app _ (t.app (m := op ⦋0⦌) (ComposableArrows.mk₀ d'))))
    (η : Φ ⋙ CostructuredArrow.proj j d ⟶ Ψ ⋙ CostructuredArrow.proj j d')
    (hη : ∀ X, j.map (η.app X) ≫ (Ψ.obj X).hom = (Φ.obj X).hom ≫ f)
    (hinv : ∀ X, SSet.IsEquivalenceEdge_o (SSet.Edge.mk'
      (t.app (m := op ⦋1⦌) (ComposableArrows.mk₁ (j.map (η.app X)))))) :
    SSet.IsEquivalenceEdge_o (SSet.Edge.mk'
      ((F.map h).app (op ⦋1⦌) (t.app (m := op ⦋1⦌) (ComposableArrows.mk₁ f)))) := by
  unfold sliceCylinder at hk hk₁
  let P := t.slicePush h
  let T : Fin 2 × A ⥤ Over d' := (𝟭 (Fin 2)).prod Φ ⋙ commaSlice j d ⋙ Over.map f
  let T' : Fin 2 × A ⥤ Over d' := (𝟭 (Fin 2)).prod Ψ ⋙ commaSlice j d'
  let T₀ : Fin 2 × A ⥤ Over d' := Functor.uncurry.obj (ComposableArrows.mk₁
    ({ app := fun _ ↦ Over.mkIdTerminal.from _
       naturality := fun _ _ _ ↦ Over.mkIdTerminal.hom_ext _ _ } :
      Φ ⋙ CostructuredArrow.toOver j d ⋙ Over.map f ⟶ (Functor.const _).obj (Over.mk (𝟙 d'))))
  let θ₁ : T ⟶ T₀ :=
    { app := fun x ↦ match x with
        | (0, X) => 𝟙 _
        | (1, _) => Over.mkIdTerminal.from _
      naturality := fun ⟨i, X⟩ ⟨l, Y⟩ ⟨u', g⟩ ↦ by
        match i, l with
        | 0, 0 =>
          refine Over.OverMorphism.ext ?_
          show (𝟙 _ ≫ j.map (Φ.map g).left) ≫ 𝟙 _ = 𝟙 _ ≫ (𝟙 _ ≫ j.map (Φ.map g).left)
          exact (Category.comp_id _).trans (Category.id_comp _).symm
        | 0, 1 => exact Over.mkIdTerminal.hom_ext _ _
        | 1, 0 => exact absurd (leOfHom u' : (1 : Fin 2) ≤ 0) (by decide)
        | 1, 1 => exact Over.mkIdTerminal.hom_ext _ _ }
  let θ₂ : T₀ ⟶ T' :=
    { app := fun x ↦ match x with
        | (0, X) => Over.homMk (j.map (η.app X)) (hη X)
        | (1, _) => 𝟙 (Over.mk (𝟙 d'))
      naturality := fun ⟨i, X⟩ ⟨l, Y⟩ ⟨u', g⟩ ↦ by
        match i, l with
        | 0, 0 =>
          refine Over.OverMorphism.ext ?_
          show (𝟙 _ ≫ j.map (Φ.map g).left) ≫ j.map (η.app Y) =
            j.map (η.app X) ≫ (𝟙 _ ≫ j.map (Ψ.map g).left)
          rw [Category.id_comp, Category.id_comp]
          exact (j.map_comp _ _).symm.trans
            ((congrArg j.map (η.naturality g)).trans (j.map_comp _ _))
        | 0, 1 => exact Over.mkIdTerminal.hom_ext _ _
        | 1, 0 => exact absurd (leOfHom u' : (1 : Fin 2) ≤ 0) (by decide)
        | 1, 1 => exact Over.mkIdTerminal.hom_ext _ _ }
  have hsub : ∀ u v : Over.mk (𝟙 d') ⟶ Over.mk (𝟙 d'), u = v :=
    fun u v ↦ Over.mkIdTerminal.hom_ext _ _
  have hT₀ : Prod.sectR (1 : Fin 2) A ⋙ T₀ = (Functor.const A).obj (Over.mk (𝟙 d')) :=
    CategoryTheory.Functor.hext (fun _ ↦ rfl) fun _ _ _ ↦ heq_of_eq (hsub _ _)
  have hid : SSet.IsEquivalenceEdge_o ((nerveEdge (𝟙 (Over.mk (𝟙 d')))).map P) := by
    let p₁ : (SSet.uliftFunctor.{u, 0}.obj (nerve (Over d'))) _⦋0⦌ :=
      ⟨ComposableArrows.mk₀ (Over.mk (𝟙 d'))⟩
    refine SSet.isEquivalenceEdge_of_edge_eq (e := (SSet.Edge.id p₁).map P) ?_
      (Nonempty.map (fun I ↦ I.map P) ⟨SSet.Edge.InvStruct.invStructId p₁⟩)
    refine congrArg (P.app (op ⦋1⦌)) (ULift.ext _ _ ?_)
    exact ComposableArrows.ext₁ rfl rfl (hsub _ _)
  obtain ⟨L₂, hL₂, h₂⟩ := exists_homotopy_nerveCylinder θ₂ P (fun x ↦ by
      obtain ⟨i, X⟩ := x
      match i with
      | 0 =>
        refine SSet.isEquivalenceEdge_of_edge_eq ?_
          (SSet.isEquivalenceEdge_mk'_app (hinv X) (F.map (G.map (Ψ.obj X).hom ≫ h)))
        exact (t.slicePush_mk₁ h (θ₂.app (0, X))).symm
      | 1 =>
        refine SSet.isEquivalenceEdge_of_edge_eq ?_ hid
        refine congrArg (P.app (op ⦋1⦌)) (ULift.ext _ _ ?_)
        exact ComposableArrows.ext₁ rfl rfl (hsub _ _)) (𝟙 _) hT₀
    (CategoryTheory.Functor.hext (fun _ ↦ rfl) fun _ _ _ ↦ heq_of_eq (hsub _ _))
    fun X ↦ heq_of_eq (hsub _ _)
  have htgt : (F.map h).app (op ⦋0⦌) (t.app (m := op ⦋0⦌) (ComposableArrows.mk₀ d')) =
      P.app (op ⦋0⦌) ⟨ComposableArrows.mk₀ (Over.mk (𝟙 d'))⟩ := by
    have key : ∀ (a a' : ComposableArrows D 0), a = a' →
        ∀ (v : G.obj a.right ⟶ c) (v' : G.obj a'.right ⟶ c), HEq v v' →
        (F.map v).app (op ⦋0⦌) (t.app (m := op ⦋0⦌) a) =
          (F.map v').app (op ⦋0⦌) (t.app (m := op ⦋0⦌) a') := by
      rintro a _ rfl v v' h
      rw [eq_of_heq h]
    refine key (ComposableArrows.mk₀ d')
      (ComposableArrows.mk₀ (Over.mk (𝟙 d')) ⋙ Over.forget d')
      (ComposableArrows.ext₀ rfl) _ _ (heq_of_eq ?_)
    exact (Category.id_comp h).symm.trans (congrArg (· ≫ h) (G.map_id d').symm)
  rw [htgt] at hk
  have hk₀ := (SSet.IsColimitCylinder.iff_of_homotopy L₂ hL₂ _ hid h₂).2 hk
  let M := nerveCylinder.{u} A ▷ Δ[1] ≫ nerveCylinder (Fin 2 × A) ≫
    SSet.uliftFunctor.{u, 0}.map (nerveMap (Functor.uncurry.obj (ComposableArrows.mk₁ θ₁))) ≫ P
  let L₁ : SSet.Homotopy (nerveCylinder A ≫ SSet.uliftFunctor.{u, 0}.map (nerveMap T) ≫ P)
      (nerveCylinder A ≫ SSet.uliftFunctor.{u, 0}.map (nerveMap T₀) ≫ P) :=
    SSet.Homotopy.ofCylinder M
      (by rw [SSet.ι₀_comp_assoc, reassoc_of% ι₀_nerveCylinder_mk₁ θ₁])
      (by rw [SSet.ι₁_comp_assoc, reassoc_of% ι₁_nerveCylinder_mk₁ θ₁])
  let e₁ := (nerveEdge (Over.mkIdTerminal.from ((Over.map f).obj (Over.mk (𝟙 d))))).map P
  have hT : Prod.sectR (1 : Fin 2) A ⋙ T =
      (Functor.const A).obj ((Over.map f).obj (Over.mk (𝟙 d))) :=
    CategoryTheory.Functor.hext (fun _ ↦ rfl) fun _ _ _ ↦ heq_of_eq
      ((congrArg (Over.map f).map (Over.mkIdTerminal.hom_ext _ _)).trans
        ((Over.map f).map_id _))
  have g₀ : SSet.ι₀ ▷ Δ[1] ≫ L₁.h = fst _ _ ≫
      SSet.uliftFunctor.{u, 0}.map (nerveMap (Prod.sectR (0 : Fin 2) A ⋙ T)) ≫ P := by
    show SSet.ι₀ ▷ Δ[1] ≫ M = _
    have e : Prod.sectR (0 : Fin 2) A ⋙ T = Prod.sectR (0 : Fin 2) A ⋙ T₀ :=
      CategoryTheory.Functor.hext (fun _ ↦ rfl) fun X Y g ↦ heq_of_eq
        (Over.OverMorphism.ext rfl)
    rw [reassoc_of% ι₀_whiskerRight_nerveCylinder_mk₁ θ₁ e fun _ ↦ HEq.rfl]
  have g₁ : SSet.ι₁ ▷ Δ[1] ≫ L₁.h = snd _ _ ≫ SSet.yonedaEquiv.symm e₁.edge := by
    show SSet.ι₁ ▷ Δ[1] ≫ M = _
    rw [reassoc_of% ι₁_whiskerRight_nerveCylinder_mk₁ θ₁ (Over.mkIdTerminal.from _) hT hT₀
      fun _ ↦ heq_of_eq (Over.mkIdTerminal.hom_ext _ _)]
    exact congrArg (snd _ _ ≫ ·) (SSet.yonedaEquiv_symm_comp _ P)
  have hsrc : (F.map (G.map f ≫ h)).app (op ⦋0⦌) (t.app (m := op ⦋0⦌) (ComposableArrows.mk₀ d)) =
      P.app (op ⦋0⦌) ⟨ComposableArrows.mk₀ ((Over.map f).obj (Over.mk (𝟙 d)))⟩ := by
    have key : ∀ (a a' : ComposableArrows D 0), a = a' →
        ∀ (v : G.obj a.right ⟶ c) (v' : G.obj a'.right ⟶ c), HEq v v' →
        (F.map v).app (op ⦋0⦌) (t.app (m := op ⦋0⦌) a) =
          (F.map v').app (op ⦋0⦌) (t.app (m := op ⦋0⦌) a') := by
      rintro a _ rfl v v' h
      rw [eq_of_heq h]
    refine key (ComposableArrows.mk₀ d)
      (ComposableArrows.mk₀ ((Over.map f).obj (Over.mk (𝟙 d))) ⋙ Over.forget d')
      (ComposableArrows.ext₀ rfl) _ _ (heq_of_eq ?_)
    exact congrArg (fun v ↦ G.map v ≫ h) (Category.id_comp f).symm
  rw [hsrc, ← t.map_slicePush f h] at hk₁
  replace hk₁ : SSet.IsColimitCylinder
      (nerveCylinder A ≫ SSet.uliftFunctor.{u, 0}.map (nerveMap T) ≫ P)
      (P.app (op ⦋0⦌) ⟨ComposableArrows.mk₀ ((Over.map f).obj (Over.mk (𝟙 d)))⟩) := hk₁
  have he := SSet.IsColimitCylinder.isEquivalenceEdge hk₁ hk₀ L₁ e₁ g₀ g₁
  let u := Over.mkIdTerminal.from ((Over.map f).obj (Over.mk (𝟙 d)))
  have hu : u.left = f :=
    (Category.comp_id _).symm.trans ((Over.w u).trans (Category.id_comp f))
  refine SSet.isEquivalenceEdge_of_edge_eq ?_ he
  refine (t.slicePush_mk₁ h u).trans ?_
  rw [hu]
  exact congrArg (fun v ↦ (F.map v).app (op ⦋1⦌) (t.app (m := op ⦋1⦌) (ComposableArrows.mk₁ f)))
    ((congrArg (· ≫ h) (G.map_id d')).trans (Category.id_comp h))

end Canon.NerveSection
