import Canon.Other.Proofs.Lemmas.Category.Collage
import Canon.Other.Proofs.Lemmas.HigherCategory.NerveSection.Equivalence
import Canon.Other.Proofs.Lemmas.HigherCategory.NerveSection.LeftExtendedEdge
import Canon.Other.Proofs.Lemmas.HigherCategory.NerveSection.LeftExtension
import Canon.Other.Proofs.Lemmas.HigherCategory.NerveSection.Pointwise
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.EquivalenceTriangle

/-!
# Sections pulled back along a localising functor

Let `p : T ⥤ B` be surjective on objects with all the functors from the objects of `T` over `b`
to those of `B` over `b` homotopy final. Two sections over `B` with values in quasicategories are
then equivalent as soon as their pullbacks along `p` are: seen on the collage of `p` they are left
extended from `T`.

## Main results

* `Canon.NerveSection.isEquivalentTo_of_pullback`
-/

open CategoryTheory MonoidalCategory Opposite Simplicial Limits
open CartesianMonoidalCategory (fst snd lift)

universe u

namespace Canon.NerveSection

variable {I T B : Type} [SmallCategory I] [SmallCategory T] [SmallCategory B]
  {G : B ⥤ I} {F : I ⥤ SSet.{u}} (p : T ⥤ B)

open FunctorCollage

/-- The functor `p` and the identity of `B`, as a retraction of the collage onto `B`. -/
def toTarget : FunctorCollage p ⥤ B :=
  desc p (𝟭 B) (𝟙 p : p ⟶ p ⋙ 𝟭 B)

/-- The arrows into an object of the target of the collage, as arrows into it in the target. -/
def collageComma (b : B) :
    CostructuredArrow (inclLeft p) (FunctorCollage.right (q := p) b) ⥤
      CostructuredArrow p b where
  obj x := CostructuredArrow.mk (Y := x.left) (show p.obj x.left ⟶ b from x.hom)
  map f := CostructuredArrow.homMk f.left (CostructuredArrow.w f)

instance (b : B) : (collageComma p b).Faithful where
  map_injective h := CostructuredArrow.hom_ext _ _
    (congrArg (fun q ↦ q.left) h :)

instance (b : B) : (collageComma p b).Full where
  map_surjective f := ⟨CostructuredArrow.homMk f.left (CostructuredArrow.w f), rfl⟩

instance (b : B) : (collageComma p b).EssSurj where
  mem_essImage x := ⟨CostructuredArrow.mk (S := inclLeft p) (Y := x.left)
    (T := FunctorCollage.right (q := p) b) x.hom, ⟨Iso.refl _⟩⟩

instance (b : B) : (collageComma p b).IsEquivalence where

/-- The arrows into an object of the target of the collage, as the arrows of the target into it. -/
def collageSlice (b : B) :
    CostructuredArrow (inclLeft p) (FunctorCollage.right (q := p) b) ⥤
      CostructuredArrow (𝟭 B) b :=
  collageComma p b ⋙ CostructuredArrow.toOver p b

theorem prod_collageSlice_comp_commaProj (b : B) :
    (𝟭 (Fin 2)).prod (collageSlice p b) ⋙ commaProj (𝟭 B) b =
      commaProj (inclLeft p) (FunctorCollage.right b) ⋙ toTarget p := by
  refine CategoryTheory.Functor.hext (fun x ↦ ?_) ?_
  · obtain ⟨i, x⟩ := x
    match i with
    | 0 => rfl
    | 1 => rfl
  · rintro ⟨i, x⟩ ⟨l, y⟩ ⟨h, f⟩
    match i, l with
    | 0, 0 =>
      refine heq_of_eq ?_
      show 𝟙 _ ≫ p.map f.left = (toTarget p).map (𝟙 _ ≫ (inclLeft p).map f.left)
      rw [Category.id_comp, Category.id_comp]
      rfl
    | 0, 1 => exact heq_of_eq (Category.id_comp _).symm
    | 1, 0 => exact absurd (leOfHom h : (1 : Fin 2) ≤ 0) (by decide)
    | 1, 1 => exact HEq.rfl

/-- A section over the target, seen on the collage, is left extended from the source. -/
theorem isLeftExtended_pullback_toTarget (hF : ∀ i, SSet.Quasicategory (F.obj i))
    (hp : ∀ (b : B) (l : Over b),
      IsWeakEquivalence (terminal.from (nerve (StructuredArrow l (CostructuredArrow.toOver p b)))))
    (s : NerveSection (nerveMap G) F) :
    (show NerveSection (nerveMap (toTarget p ⋙ G)) F from
      s.pullback (nerveMap (toTarget p))).IsLeftExtended (inclLeft p) := by
  refine isLeftExtended_of_atObject _ fun d c h ↦ ?_
  have := hF c
  cases d with
  | left c₀ => exact isColimitCylinder_atObject_obj (j := inclLeft p) _ c₀ h
  | right b =>
    have hs : s.IsLeftExtended (𝟭 B) := isLeftExtended_of_atObject s fun d c h ↦
      have := hF c
      isColimitCylinder_atObject_obj (j := 𝟭 B) s d h
    have hk := hs.isColimitCylinder_slice (d := b) h (collageSlice p b) fun l ↦
      let l' : Over b := l
      have e : (StructuredArrow.pre l' (collageComma p b)
          (CostructuredArrow.toOver p b)).IsEquivalence :=
        StructuredArrow.isEquivalence_pre _ _ _
      @isWeakEquivalence_terminalFrom_nerve_of_isEquivalence _ _ _ _
        (StructuredArrow.pre l' (collageComma p b) (CostructuredArrow.toOver p b)) e (hp b l')
    convert hk using 1
    case e'_4 =>
      refine congrArg ((F.map h).app (op ⦋0⦌)) (eq_of_heq ?_)
      exact app_congr_heq s (X := nerve B) (ComposableArrows.ext₀ rfl)
    refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun ⟨σ, e⟩ ↦ ?_
    let x : ComposableArrows (Fin 2 × CostructuredArrow (inclLeft p)
        (FunctorCollage.right (q := p) b)) m.unop.len :=
      Functor.prod' (SimplexCategory.toCat.map (SSet.stdSimplex.objEquiv e)).toFunctor σ.down
    have key : ∀ (y y' : ComposableArrows B m.unop.len), y = y' →
        ∀ (a : G.obj y.right ⟶ G.obj b) (a' : G.obj y'.right ⟶ c), HEq (a ≫ h) a' →
        (F.map h).app m ((F.map a).app m (s.app y)) = (F.map a').app m (s.app y') := by
      rintro y _ rfl a a' ha
      rw [← eq_of_heq ha]
      exact (ConcreteCategory.congr_hom (NatTrans.congr_app (F.map_comp a h) m) _).symm
    refine key (x ⋙ commaProj (inclLeft p) _ ⋙ toTarget p)
      (x ⋙ (𝟭 (Fin 2)).prod (collageSlice p b) ⋙ commaSlice (𝟭 B) b ⋙ Over.forget b) ?_ _ _ ?_
    · rw [commaSlice_comp_forget, prod_collageSlice_comp_commaProj]
    · show HEq ((toTarget p ⋙ G).map
          ((commaToConst (inclLeft p) _).app x.right) ≫ h)
        (G.map ((commaSlice (𝟭 B) b).obj
          (((𝟭 (Fin 2)).prod (collageSlice p b)).obj x.right)).hom ≫ h)
      generalize x.right = q
      obtain ⟨i, X⟩ := q
      match i with
      | 0 => exact heq_of_eq (congrArg (fun q ↦ G.map q ≫ h) (Category.id_comp _))
      | 1 => rfl

/-- The two ends of the interval, as constant simplices. -/
def intervalEnds : (Functor.const SimplexCategoryᵒᵖ).obj Bool ⟶ (Δ[1] : SSet.{0}) where
  app m := ↾fun k ↦ SSet.stdSimplex.const 1 (cond k 1 0) m
  naturality _ _ _ := rfl

instance : Mono intervalEnds := by
  have : ∀ m, Mono (intervalEnds.app m) := fun m ↦ (mono_iff_injective _).2 fun a b h ↦ by
    have h' := congrArg (fun z ↦ (SSet.stdSimplex.objEquiv z).toOrderHom 0) h
    change (cond a 1 0 : Fin 2) = cond b 1 0 at h'
    cases a <;> cases b <;> first | rfl | exact absurd h' (by decide)
  exact NatTrans.mono_of_mono_app _

theorem nerveMap_const_mk₀ {A C : Type} [SmallCategory A] [SmallCategory C] (f : A ⥤ C) (a : A) :
    (nerveMap f).app (op ⦋1⦌)
        ((nerve A).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op (ComposableArrows.mk₀ a)) =
      (nerve C).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op (ComposableArrows.mk₀ (f.obj a)) :=
  (NatTrans.naturality_apply (nerveMap f) (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op
    (ComposableArrows.mk₀ a : (nerve A).obj (op ⦋0⦌))).trans
      (congrArg _ (ComposableArrows.ext₀ rfl :
        (nerveMap f).app (op ⦋0⦌) (ComposableArrows.mk₀ a) = ComposableArrows.mk₀ (f.obj a)))

/-- The image of the simplex of a square given by two monotone maps. -/
def squareSimplex {Q : SSet.{u}}
    (ν : SSet.uliftFunctor.{u, 0}.obj (nerve (Fin 2) ⊗ (Δ[1] : SSet.{0})) ⟶ Q) (m : ℕ)
    (f g : Fin (m + 1) →o Fin 2) : Q.obj (op ⦋m⦌) :=
  ν.app _ ⟨(f.monotone.functor, SSet.stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk g))⟩

theorem δ_squareSimplex {Q : SSet.{u}}
    (ν : SSet.uliftFunctor.{u, 0}.obj (nerve (Fin 2) ⊗ (Δ[1] : SSet.{0})) ⟶ Q)
    (f g : Fin 3 →o Fin 2) (i : Fin 3) :
    SimplicialObject.δ Q i (squareSimplex ν 2 f g) = squareSimplex ν 1
      (f.comp (SimplexCategory.δ i).toOrderHom) (g.comp (SimplexCategory.δ i).toOrderHom) :=
  (NatTrans.naturality_apply ν (SimplexCategory.δ i).op _).symm

/-- A square with three equivalences as sides has a fourth. -/
theorem isEquivalenceEdge_square {Q : SSet.{u}} [SSet.Quasicategory Q]
    (ν : SSet.uliftFunctor.{u, 0}.obj (nerve (Fin 2) ⊗ (Δ[1] : SSet.{0})) ⟶ Q)
    (hsrc : SSet.IsEquivalenceEdge_o
      (SSet.Edge.mk' (squareSimplex ν 1 (OrderHom.const _ 0) OrderHom.id)))
    (hend : ∀ k : Bool, SSet.IsEquivalenceEdge_o
      (SSet.Edge.mk' (squareSimplex ν 1 OrderHom.id (OrderHom.const _ (cond k 1 0))))) :
    SSet.IsEquivalenceEdge_o
      (SSet.Edge.mk' (squareSimplex ν 1 (OrderHom.const _ 1) OrderHom.id)) := by
  let P := squareSimplex ν
  let idHom : Fin 2 →o Fin 2 := OrderHom.id
  let cst : ∀ {k : ℕ}, Fin 2 → (Fin k →o Fin 2) := fun {k} j ↦ OrderHom.const _ j
  let lo : Fin 3 →o Fin 2 := ⟨![0, 0, 1], by decide⟩
  let hi : Fin 3 →o Fin 2 := ⟨![0, 1, 1], by decide⟩
  have face := δ_squareSimplex ν
  have hdiag : SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (P 1 idHom idHom)) := by
    refine SSet.isEquivalenceEdge_of_edge_eq ?_ ((isEquivalenceEdge_triangle (P 2 lo hi) ?_).1 ?_)
    · exact (face lo hi 1).trans (congr_arg₂ (P 1) (by ext i; fin_cases i <;> rfl)
        (by ext i; fin_cases i <;> rfl))
    · rw [face]
      exact (congr_arg₂ (fun f g ↦ SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (P 1 f g)))
        (show lo.comp (SimplexCategory.δ 0).toOrderHom = idHom by ext i; fin_cases i <;> rfl)
        (show hi.comp (SimplexCategory.δ 0).toOrderHom = cst 1 by ext i; fin_cases i <;> rfl)) ▸
          hend true
    · rw [face]
      exact (congr_arg₂ (fun f g ↦ SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (P 1 f g)))
        (show lo.comp (SimplexCategory.δ 2).toOrderHom = cst 0 by ext i; fin_cases i <;> rfl)
        (show hi.comp (SimplexCategory.δ 2).toOrderHom = idHom by ext i; fin_cases i <;> rfl)) ▸
          hsrc
  refine SSet.isEquivalenceEdge_of_edge_eq ?_
    ((isEquivalenceEdge_triangle_left (P 2 hi lo) ?_).2 ?_)
  · exact (face hi lo 0).trans (congr_arg₂ (P 1) (by ext i; fin_cases i <;> rfl)
      (by ext i; fin_cases i <;> rfl))
  · rw [face]
    exact (congr_arg₂ (fun f g ↦ SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (P 1 f g)))
      (show hi.comp (SimplexCategory.δ 2).toOrderHom = idHom by ext i; fin_cases i <;> rfl)
      (show lo.comp (SimplexCategory.δ 2).toOrderHom = cst 0 by ext i; fin_cases i <;> rfl)) ▸
        hend false
  · rw [face]
    exact (congr_arg₂ (fun f g ↦ SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (P 1 f g)))
      (show hi.comp (SimplexCategory.δ 1).toOrderHom = idHom by ext i; fin_cases i <;> rfl)
      (show lo.comp (SimplexCategory.δ 1).toOrderHom = idHom by ext i; fin_cases i <;> rfl)) ▸
        hdiag

/-- A family over the interval on the collage with equivalences at an object `c` of the source and
degenerate values at the ends over the arrow from `c` has an equivalence at its image. -/
theorem isEquivalenceEdge_target (hF : ∀ i, SSet.Quasicategory (F.obj i)) (c : T)
    (W : NerveSection (fst (nerve (FunctorCollage p)) (Δ[1] : SSet.{0}) ≫
      nerveMap (toTarget p ⋙ G)) F)
    (hc : SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (W.app (m := op ⦋1⦌)
      ((nerve (FunctorCollage p)).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op
        (ComposableArrows.mk₀ ((inclLeft p).obj c)),
        SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)))))
    (v : Bool → NerveSection (nerveMap G) F)
    (hv : ∀ (k : Bool) {m} (x : (nerve (FunctorCollage p)).obj m),
      HEq (W.app (m := m) (x, SSet.stdSimplex.const 1 (cond k 1 0) m))
        (((v k).pullback (nerveMap (toTarget p))).app x)) :
    SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (W.app (m := op ⦋1⦌)
      ((nerve (FunctorCollage p)).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op
        (ComposableArrows.mk₀ ((inclRight p).obj (p.obj c))),
        SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)))) := by
  let b := p.obj c
  let a : (inclLeft p).obj c ⟶ (inclRight p).obj b := (𝟙 b :)
  let Φ : Fin 2 ⥤ FunctorCollage p := ComposableArrows.mk₁ a
  have hΦ : ∀ i, (toTarget p).obj (Φ.obj i) = b := fun i ↦ by
    match i with
    | 0 => rfl
    | 1 => rfl
  have hΦmap : ∀ {i i' : Fin 2} (f : i ⟶ i'),
      (toTarget p).map (Φ.map f) = eqToHom ((hΦ i).trans (hΦ i').symm) := fun {i i'} f ↦ by
    match i, i' with
    | 0, 0 => exact p.map_id c
    | 0, 1 => exact Category.id_comp _
    | 1, 0 => exact absurd (leOfHom f : (1 : Fin 2) ≤ 0) (by decide)
    | 1, 1 => rfl
  let U := W.pullback (nerveMap Φ ▷ (Δ[1] : SSet.{0}))
  let α : ∀ {m : SimplexCategoryᵒᵖ} (x : (nerve (Fin 2) ⊗ (Δ[1] : SSet.{0})).obj m),
      G.obj ((toTarget p).obj (Φ.obj x.1.right)) ⟶ G.obj b :=
    fun {m} x ↦ G.map (eqToHom (hΦ _))
  let ν : SSet.uliftFunctor.{u, 0}.obj (nerve (Fin 2) ⊗ (Δ[1] : SSet.{0})) ⟶ F.obj (G.obj b) :=
    U.pushforward (fun {_} x ↦ α x) fun {m m'} g x ↦ by
      show G.map (eqToHom _) = _
      refine Eq.trans ?_ (congrArg (fun q ↦ (eqToHom _ ≫ q) ≫ G.map (eqToHom _))
        (congrArg G.map (hΦmap ((show ComposableArrows (Fin 2) m.unop.len from x.1).map
          (homOfLE (Fin.le_last (g.unop.toOrderHom (Fin.last m'.unop.len)))))))).symm
      simp only [eqToHom_map]
      erw [eqToHom_trans, eqToHom_trans]
  let P : ∀ (m : ℕ) (f g : Fin (m + 1) →o Fin 2), (F.obj (G.obj b)).obj (op ⦋m⦌) :=
    squareSimplex ν
  let idHom : Fin 2 →o Fin 2 := OrderHom.id
  let cst : ∀ {k : ℕ}, Fin 2 → (Fin k →o Fin 2) := fun {k} j ↦ OrderHom.const _ j
  have hend : ∀ k : Bool,
      SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (P 1 idHom (cst (cond k 1 0)))) := by
    intro k
    let y : (nerve (FunctorCollage p)) _⦋1⦌ := (idHom.monotone.functor ⋙ Φ)
    let y' : (nerve B) _⦋1⦌ := ((show ComposableArrows _ 1 from y) ⋙ toTarget p)
    have e : y' = (nerve B).map (SimplexCategory.σ 0).op (ComposableArrows.mk₀ b) := by
      refine CategoryTheory.Functor.ext (fun i ↦ hΦ i) fun i i' f ↦ ?_
      refine (hΦmap _).trans ?_
      show eqToHom _ = eqToHom _ ≫ 𝟙 b ≫ eqToHom _
      rw [Category.id_comp]
      exact (eqToHom_trans _ _).symm
    refine SSet.isEquivalenceEdge_of_edge_eq
      (e := SSet.Edge.id ((v k).app (m := op ⦋0⦌) (ComposableArrows.mk₀ b))) ?_
      ⟨SSet.Edge.InvStruct.invStructId _⟩
    have key : ∀ (w : (nerve B) _⦋1⦌), w = (nerve B).map (SimplexCategory.σ 0).op
        (ComposableArrows.mk₀ b) → ∀ (q : G.obj (show ComposableArrows B 1 from w).right ⟶ G.obj b),
        HEq q (𝟙 (G.obj b)) →
        (F.map q).app _ ((v k).app (m := op ⦋1⦌) w) =
          (F.obj (G.obj b)).map (SimplexCategory.σ 0).op
            ((v k).app (m := op ⦋0⦌) (ComposableArrows.mk₀ b)) := by
      rintro w rfl q hq
      obtain rfl := eq_of_heq hq
      refine Eq.trans ?_ ((v k).compat (SimplexCategory.σ 0).op
        (ComposableArrows.mk₀ b : (nerve B).obj (op ⦋0⦌)))
      refine congrArg (fun q ↦ (F.map q).app _ _) ?_
      show 𝟙 (G.obj b) = eqToHom rfl ≫ G.map (𝟙 b)
      rw [G.map_id, eqToHom_refl, Category.comp_id]
    refine (SSet.Edge.id_edge _).trans (Eq.trans (key y' e (G.map (eqToHom (hΦ 1))) ?_).symm ?_)
    · have h1 : ∀ {X Y : I} (h : X = Y), HEq (eqToHom h) (𝟙 Y) := by rintro X _ rfl; rfl
      exact (heq_of_eq (eqToHom_map G _)).trans (h1 _)
    · exact congrArg (fun q ↦ (F.map (G.map (eqToHom (hΦ 1)))).app (op ⦋1⦌) q)
        (eq_of_heq (hv k y)).symm
  have hsrc : SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (P 1 (cst 0) idHom)) := by
    have e : ((nerveMap Φ).app (op ⦋1⦌) ((cst (k := 2) 0).monotone.functor),
        SSet.stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk idHom)) =
        (((nerve (FunctorCollage p)).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op
          (ComposableArrows.mk₀ ((inclLeft p).obj c)),
          SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) :
          (nerve (FunctorCollage p) ⊗ (Δ[1] : SSet.{0})).obj (op ⦋1⦌)) :=
      Prod.ext (ComposableArrows.ext₁ rfl rfl ((Φ.map_id 0).trans
        ((Category.id_comp _).trans (Category.comp_id _)).symm)) rfl
    refine SSet.isEquivalenceEdge_mk'_app ?_ (F.map (G.map (eqToHom (hΦ _))))
    exact isEquivalenceEdge_app_congr (s := W) e.symm hc
  have htgt : SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (P 1 (cst 1) idHom)) :=
    have := hF (G.obj b)
    isEquivalenceEdge_square ν hsrc hend
  have e : ((nerveMap Φ).app (op ⦋1⦌) ((cst (k := 2) 1).monotone.functor),
      SSet.stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk idHom)) =
      (((nerve (FunctorCollage p)).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op
        (ComposableArrows.mk₀ ((inclRight p).obj b)),
        SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) :
        (nerve (FunctorCollage p) ⊗ (Δ[1] : SSet.{0})).obj (op ⦋1⦌)) :=
    Prod.ext (ComposableArrows.ext₁ rfl rfl ((Φ.map_id 1).trans
      ((Category.id_comp _).trans (Category.comp_id _)).symm)) rfl
  refine isEquivalenceEdge_app_congr (s := W) e ?_
  refine SSet.isEquivalenceEdge_of_map_eqToHom (F := F) (congrArg G.obj (hΦ 1)) _ ?_
  rw [← eqToHom_map G]
  exact htgt

/-- Two sections over `B` whose pullbacks along `p` are equivalent are equivalent, when `p` is
surjective on objects and homotopy final between the slices over each object. -/
theorem isEquivalentTo_of_pullback (hF : ∀ i, SSet.Quasicategory (F.obj i))
    (hobj : Function.Surjective p.obj)
    (hp : ∀ (b : B) (l : Over b),
      IsWeakEquivalence (terminal.from (nerve (StructuredArrow l (CostructuredArrow.toOver p b)))))
    {s t : NerveSection (nerveMap G) F}
    (h : (s.pullback (nerveMap p)).IsEquivalentTo fun {_} x ↦ (t.pullback (nerveMap p)).app x) :
    s.IsEquivalentTo fun {_} x ↦ t.app x := by
  obtain ⟨H, H₀, H₁, hH⟩ := h
  let r := toTarget p
  let v : Bool → NerveSection (nerveMap (r ⋙ G)) F := fun k ↦
    cond k (t.pullback (nerveMap r)) (s.pullback (nerveMap r))
  let sA : NerveSection (fst (nerve (FunctorCollage p)) ((Functor.const SimplexCategoryᵒᵖ).obj Bool)
      ≫ nerveMap (r ⋙ G)) F :=
    { app := fun {m} x ↦ (v x.2).app x.1
      compat := fun {m m'} g x ↦ (v x.2).compat g x.1 }
  let sB : NerveSection ((nerveMap (inclLeft p) ▷ (Δ[1] : SSet.{0})) ≫
      fst (nerve (FunctorCollage p)) (Δ[1] : SSet.{0}) ≫ nerveMap (r ⋙ G)) F :=
    { app := fun {m} x ↦ H.app x
      compat := fun {m m'} g x ↦ H.compat g x }
  have hends : ∀ (k : Bool) {m} (x : (nerve T).obj m),
      H.app (m := m) (x, SSet.stdSimplex.const 1 (cond k 1 0) m) =
        (v k).app ((nerveMap (inclLeft p)).app m x) := by
    intro k m x
    cases k
    · exact H₀ x
    · exact H₁ x
  have hvert : ∀ b : (Δ[1] : SSet.{0}) _⦋0⦌, ∃ k : Bool,
      b = SSet.stdSimplex.const 1 (cond k 1 0) _ := by
    intro b
    obtain ⟨i, rfl⟩ : ∃ i : Fin 2, b = SSet.stdSimplex.const 1 i _ :=
      ⟨SSet.stdSimplex.obj₀Equiv b, (SSet.stdSimplex.obj₀Equiv.symm_apply_apply b).symm⟩
    fin_cases i
    · exact ⟨false, rfl⟩
    · exact ⟨true, rfl⟩
  obtain ⟨W, hWA, hWB, -⟩ := exists_leftExtension hF (inclLeft p) (injective_inclLeft_obj (q := p))
    intervalEnds sA sB (fun {m} x ↦ (heq_of_eq (hends x.2 x.1)).symm)
    (fun a ↦ by
      cases a
      · exact isLeftExtended_pullback_toTarget p hF hp s
      · exact isLeftExtended_pullback_toTarget p hF hp t)
    (fun b ↦ by
      obtain ⟨k, rfl⟩ := hvert b
      refine ⟨v k, ?_, fun {m} x ↦ ?_⟩
      · cases k
        · exact isLeftExtended_pullback_toTarget p hF hp s
        · exact isLeftExtended_pullback_toTarget p hF hp t
      · refine (heq_of_eq (hends k x)).symm.trans (app_congr_heq H (Prod.ext rfl ?_))
        exact (NatTrans.naturality_apply intervalEnds (m.unop.const ⦋0⦌ 0).op k))
  let ι := nerveMap (inclRight p) ▷ (Δ[1] : SSet.{0})
  let W' : NerveSection (fst (nerve B) (Δ[1] : SSet.{0}) ≫ nerveMap G) F :=
    { app := fun {m} x ↦ W.app (ι.app m x)
      compat := fun {m m'} g x ↦ W.compat g (ι.app m x) }
  refine ⟨W', fun {m} x ↦ ?_, fun {m} x ↦ ?_, fun b ↦ ?_⟩
  · exact eq_of_heq (hWA (m := m) ((nerveMap (inclRight p)).app m x, false))
  · exact eq_of_heq (hWA (m := m) ((nerveMap (inclRight p)).app m x, true))
  · obtain ⟨b, rfl⟩ : ∃ b₀, b = ComposableArrows.mk₀ b₀ :=
      ⟨_, ComposableArrows.ext₀ rfl⟩
    obtain ⟨c, rfl⟩ := hobj b
    have e := isEquivalenceEdge_target p hF c W ?_ (fun k ↦ cond k t s) fun k m x ↦ ?_
    · exact isEquivalenceEdge_app_congr (s := W) (y := ι.app _
        ((nerve B).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op (ComposableArrows.mk₀ (p.obj c)), _))
        (Prod.ext (nerveMap_const_mk₀ (inclRight p) (p.obj c)).symm rfl) e
    · have h' := hWB (m := op ⦋1⦌) ((nerve T).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op
        (ComposableArrows.mk₀ c), SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))
      refine isEquivalenceEdge_app_congr (s := W) (x := (nerveMap (inclLeft p) ▷ _).app _
        ((nerve T).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op (ComposableArrows.mk₀ c), _))
        (Prod.ext (nerveMap_const_mk₀ (inclLeft p) c) rfl) ?_
      exact (congrArg (fun z ↦ SSet.IsEquivalenceEdge_o (SSet.Edge.mk' z)) (eq_of_heq h')).mpr
        (hH (ComposableArrows.mk₀ c))
    · refine (hWA (m := m) (x, k)).trans (heq_of_eq ?_)
      cases k <;> rfl

end Canon.NerveSection
