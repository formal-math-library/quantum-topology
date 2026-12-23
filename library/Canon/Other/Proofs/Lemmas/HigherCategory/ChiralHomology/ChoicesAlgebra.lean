import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.Composite.Choices
import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.PieceValuesInverts
import Canon.Other.Proofs.Lemmas.HigherCategory.Morita.LeftExtendedAlgebra
import Canon.Other.Proofs.Lemmas.HigherCategory.NerveSection.FamilyEdge

/-!
# Choices are families of algebras

An arrow of boxes sent to an equivalence by the values on pieces gives, through the two arrows to
the bottom, an equivalence in the family of algebras of a choice. Lifting inert maps and edges of
parameters to boxes makes every family of a choice one of algebras with parameter edges
equivalences, as soon as the values invert those arrows of boxes.

## Main results

* `Canon.Bordism.PreChoice.isAlgebra_atVertex`
* `Canon.Bordism.PreChoice.isEquivalenceEdge_parameters`
* `Canon.Bordism.PreChoice.isMoritaFamily`
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite Simplicial

universe u

noncomputable section

namespace Canon

/-- In a commutative square whose vertical arrows a section sends to equivalences, it sends the
lower arrow to one when it sends the upper one to one. -/
theorem NerveSection.isEquivalenceEdge_of_square {I D : Type} [SmallCategory I] [SmallCategory D]
    {G : D ⥤ I} {F : I ⥤ SSet.{u}} (hF : ∀ i, SSet.Quasicategory (F.obj i))
    (t : NerveSection (nerveMap G) F) {x x' y y' : D} (f : x ⟶ x') (g : y ⟶ y') (v : x ⟶ y)
    (v' : x' ⟶ y') (w : v ≫ g = f ≫ v')
    (hf : SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (t.app (m := op ⦋1⦌) (ComposableArrows.mk₁ f))))
    (hv : SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (t.app (m := op ⦋1⦌) (ComposableArrows.mk₁ v))))
    (hv' : SSet.IsEquivalenceEdge_o
      (SSet.Edge.mk' (t.app (m := op ⦋1⦌) (ComposableArrows.mk₁ v')))) :
    SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (t.app (m := op ⦋1⦌) (ComposableArrows.mk₁ g))) := by
  have face : ∀ {a b c : D} (p : a ⟶ b) (q : b ⟶ c),
      (nerve D).δ 0 (ComposableArrows.mk₂ p q : (nerve D) _⦋2⦌) = ComposableArrows.mk₁ q ∧
      (nerve D).δ 1 (ComposableArrows.mk₂ p q : (nerve D) _⦋2⦌) = ComposableArrows.mk₁ (p ≫ q) ∧
      (nerve D).δ 2 (ComposableArrows.mk₂ p q : (nerve D) _⦋2⦌) = ComposableArrows.mk₁ p :=
    fun p q ↦ ⟨nerve.δ₀_mk₂_eq p q, nerve.δ₁_mk₂_eq p q, nerve.δ₂_mk₂_eq p q⟩
  let z : (nerve D) _⦋2⦌ := ComposableArrows.mk₂ f v'
  let z' : (nerve D) _⦋2⦌ := ComposableArrows.mk₂ v g
  have h₁ : SSet.IsEquivalenceEdge_o
      (SSet.Edge.mk' (t.app (m := op ⦋1⦌) (ComposableArrows.mk₁ (f ≫ v')))) := by
    have := hF (NerveSection.chain (nerveMap G) z).right
    exact isEquivalenceEdge_app_congr (face f v').2.1
      ((t.isEquivalenceEdge_face_iff z 1).1 ((Canon.isEquivalenceEdge_triangle _
        ((t.isEquivalenceEdge_face_iff z 0).2 (isEquivalenceEdge_app_congr
            (face f v').1.symm hv'))).1
          (t.isEquivalenceEdge_face_two z (isEquivalenceEdge_app_congr (face f v').2.2.symm hf))))
  rw [← w] at h₁
  have := hF (NerveSection.chain (nerveMap G) z').right
  exact isEquivalenceEdge_app_congr (face v g).1
    ((t.isEquivalenceEdge_face_iff z' 0).1 ((Canon.isEquivalenceEdge_triangle_left _
      (t.isEquivalenceEdge_face_two z' (isEquivalenceEdge_app_congr (face v g).2.2.symm hv))).2
        ((t.isEquivalenceEdge_face_iff z' 1).2 (isEquivalenceEdge_app_congr
            (face v g).2.1.symm h₁))))

namespace Bordism

variable {n : ℕ} {S : SymmetricMonoidalQuasicategory.{u}}

namespace PreChoice

variable {V : PieceValues n S} {m : SegalGamma} {k : MultiSimplex n} {a : SimplexCategory}
  {b : StructuredFamily (framingStructure n) m.card (fun i ↦ (k i).len) a}

/-- An arrow of boxes sent to an equivalence by the values gives one in the family of algebras. -/
theorem isEquivalenceEdge_toFamily (P : PreChoice V b) {c c' : FamilyBoxes k b.family.intervals}
    (u : c ⟶ c')
    (hu : SSet.IsEquivalenceEdge_o (SSet.Edge.mk' ((V.value b).app (m := op ⦋1⦌)
      (ComposableArrows.mk₁ ((u, 𝟙 (Under.mk (𝟙 m))) : (c, _) ⟶ (c', _)))))) :
    SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (P.toFamily.app (m := op ⦋1⦌)
      ((toMoritaDomain k a).app (op ⦋1⦌)
        (ComposableArrows.mk₁ ((FamilyBoxes.toOver k b.family.intervals).map u))))) := by
  have key : ∀ {Z Z' : SegalGamma} (_ : Z = Z') {x : (S.diagram.obj Z) _⦋1⦌}
      {y : (S.diagram.obj Z') _⦋1⦌}, HEq x y → SSet.IsEquivalenceEdge_o (SSet.Edge.mk' x) →
      SSet.IsEquivalenceEdge_o (SSet.Edge.mk' y) := by
    rintro Z _ rfl x y h hx
    rwa [← eq_of_heq h]
  let q := FamilyBoxes.toOver k b.family.intervals
  let h₀ : Under m := Under.mk (𝟙 m)
  let v (d : FamilyBoxes k b.family.intervals) :
      (FunctorCollage.left d, h₀) ⟶ ((FunctorCollage.right (q.obj d), h₀) : ChoiceShape m k
          b.family.intervals) :=
    ((FunctorCollage.unit q).app d, 𝟙 h₀)
  let σ : (nerve (FamilyBoxes k b.family.intervals × Under m)).obj (op ⦋1⦌) :=
    ComposableArrows.mk₁ ((u, 𝟙 h₀) : (c, h₀) ⟶ (c', h₀))
  let τ : (nerve (Bottom k a)).obj (op ⦋1⦌) := ComposableArrows.mk₁ (q.map u)
  have hbox : ((nerveMap (boxesIncl m k b.family.intervals)).app (op ⦋1⦌) σ :
      ComposableArrows (ChoiceShape m k b.family.intervals) 1) =
        ComposableArrows.mk₁ (((FunctorCollage.inclLeft q).map u, 𝟙 h₀) :
          (FunctorCollage.left c, h₀) ⟶ (FunctorCollage.left c', h₀)) :=
    ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
  have hbot : ((nerveMap (bottomIncl m k b.family.intervals)).app (op ⦋1⦌)
      ((nerveMap (bottomUnit m k a)).app (op ⦋1⦌) τ) :
      ComposableArrows (ChoiceShape m k b.family.intervals) 1) =
        ComposableArrows.mk₁ (((FunctorCollage.inclRight q).map (q.map u), 𝟙 h₀) :
          (FunctorCollage.right (q.obj c), h₀) ⟶ (FunctorCollage.right (q.obj c'), h₀)) :=
    ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
  have hleft : SSet.IsEquivalenceEdge_o (SSet.Edge.mk'
      (P.toSection.app ((nerveMap (boxesIncl m k b.family.intervals)).app (op ⦋1⦌) σ))) :=
    key rfl (P.app_boxes σ).symm hu
  have hE := P.toSection.isEquivalenceEdge_of_square (fun Z ↦ S.isQuasicategory Z)
    (((FunctorCollage.inclLeft q).map u, 𝟙 h₀) : (FunctorCollage.left c, h₀) ⟶
        (FunctorCollage.left c', h₀))
    (((FunctorCollage.inclRight q).map (q.map u), 𝟙 h₀) :
      (FunctorCollage.right (q.obj c), h₀) ⟶ (FunctorCollage.right (q.obj c'), h₀)) (v c) (v c')
    (Prod.ext ((FunctorCollage.unit q).naturality u).symm rfl)
    (NerveSection.isEquivalenceEdge_app_congr hbox hleft)
    (P.isEquivalenceEdge_unit c h₀) (P.isEquivalenceEdge_unit c' h₀)
  let σ' := (nerveMap (bottomUnit m k a)).app (op ⦋1⦌) τ
  have hE' : SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (P.toSection.app
      ((nerveMap (bottomIncl m k b.family.intervals)).app (op ⦋1⦌) σ'))) :=
    NerveSection.isEquivalenceEdge_app_congr hbot.symm hE
  have hidx : ∀ z, (choiceIndex m k b.family.intervals).obj
      ((bottomIncl m k b.family.intervals).obj z) = (bottomIndex m k a).obj z :=
    fun z ↦ congrArg (bottomIndex m k a).obj rfl
  have hbottom : SSet.IsEquivalenceEdge_o (SSet.Edge.mk' ((bottomSection P.toFamily).app σ')) :=
    key (hidx (σ' : ComposableArrows (Bottom k a × Under m) 1).right) (P.app_bottom σ') hE'
  rw [bottomSection_app_unit P.toFamily τ] at hbottom
  exact hbottom

/-- The family of algebras at an edge of the maps into `k` with parameters, read from its chain at
the bottom. -/
theorem isEquivalenceEdge_toFamily_of_eq (P : PreChoice V b)
    {c c' : FamilyBoxes k b.family.intervals} (u : c ⟶ c')
    (hu : SSet.IsEquivalenceEdge_o (SSet.Edge.mk' ((V.value b).app (m := op ⦋1⦌)
      (ComposableArrows.mk₁ ((u, 𝟙 (Under.mk (𝟙 m))) : (c, _) ⟶ (c', _))))))
    (y : (moritaDomain ((MultiSimplex.snocZero n).obj k) a) _⦋1⦌)
    (hy : ((ofMoritaDomain k a).app (op ⦋1⦌) y : ComposableArrows (Bottom k a) 1) =
      ComposableArrows.mk₁ ((FamilyBoxes.toOver k b.family.intervals).map u)) :
    SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (P.toFamily.app (m := op ⦋1⦌) y)) := by
  have key : ∀ {y y' : (moritaDomain ((MultiSimplex.snocZero n).obj k) a) _⦋1⦌}, y = y' →
      SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (P.toFamily.app (m := op ⦋1⦌) y)) →
      SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (P.toFamily.app (m := op ⦋1⦌) y')) := by
    rintro y _ rfl h
    exact h
  exact key ((congrArg _ hy.symm).trans (toMoritaDomain_ofMoritaDomain k a y))
    (P.isEquivalenceEdge_toFamily u hu)

/-- An inert arrow of the bottom over one vertex lifts to boxes. -/
theorem exists_toInertPart {x x' : (Over k)ᵒᵖ} (f : x ⟶ x')
    (hf : MultiSimplex.IsInert f.unop.left) (r : Fin (a.len + 1)) :
    ∃ (c : FamilyBoxes k b.family.intervals) (index : MultiSimplex n) (θ : index ⟶ c.index)
      (hθ : MultiSimplex.IsInert θ),
      (ComposableArrows.mk₁ ((f, 𝟙 r) : (x, r) ⟶ (x', r)) : ComposableArrows (Bottom k a) 1) =
        ComposableArrows.mk₁ ((FamilyBoxes.toOver k b.family.intervals).map
            (c.toInertPart hθ)) := by
  obtain ⟨X⟩ := x
  obtain ⟨X'⟩ := x'
  obtain ⟨l, o, rfl⟩ := X.mk_surjective
  obtain ⟨l', o', rfl⟩ := X'.mk_surjective
  obtain ⟨θ, hfθ, rfl⟩ : ∃ θ : l' ⟶ l, f.unop.left = θ ∧ θ ≫ o = o' :=
    ⟨f.unop.left, rfl, Over.w f.unop⟩
  have hθ : MultiSimplex.IsInert θ := hfθ ▸ hf
  let c : FamilyBoxes k b.family.intervals :=
    FamilyBoxes.ofOver (SimplexCategory.const ⦋0⦌ a r) o
  refine ⟨c, l', θ, hθ, ComposableArrows.ext₁ rfl rfl ?_⟩
  refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
  exact Prod.ext (Quiver.Hom.unop_inj (Over.OverMorphism.ext hfθ)) (Subsingleton.elim _ _)

/-- An edge of parameters at an object of the bottom lifts to boxes with one index. -/
theorem exists_ofOverMap (x : (Over k)ᵒᵖ) {r r' : Fin (a.len + 1)} (h : r ⟶ r') :
    ∃ (c c' : FamilyBoxes k b.family.intervals) (u : c ⟶ c'), IsIso u.index ∧
      (ComposableArrows.mk₁ ((𝟙 x, h) : (x, r) ⟶ (x, r')) : ComposableArrows (Bottom k a) 1) =
        ComposableArrows.mk₁ ((FamilyBoxes.toOver k b.family.intervals).map u) := by
  obtain ⟨X⟩ := x
  obtain ⟨l, o, rfl⟩ := X.mk_surjective
  let u : (FamilyBoxes.ofOver (SimplexCategory.δ (1 : Fin 2) ≫
      SimplexCategory.mkOfLe r r' (leOfHom h)) o : FamilyBoxes k b.family.intervals) ⟶
      FamilyBoxes.ofOver (SimplexCategory.mkOfLe r r' (leOfHom h)) o :=
    FamilyBoxes.ofOverMap _ _ o
  refine ⟨_, _, u, inferInstanceAs (IsIso (𝟙 l)), ComposableArrows.ext₁ rfl rfl ?_⟩
  refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
  exact Prod.ext (Quiver.Hom.unop_inj (Over.OverMorphism.ext rfl)) (Subsingleton.elim _ _)

/-- At every vertex the family of a choice is an algebra for the inert maps. -/
theorem isAlgebra_atVertex (P : PreChoice V b) (hV : V.InvertsInert)
    (i : Fin (((MultiSimplex.snocZero n).obj k (Fin.last n)).len + 1)) (r : Fin (a.len + 1)) :
    (P.toFamily.atVertex i r).PreservesCocartesian (MultiSimplex.inert n) := by
  intro e _ he
  let τ : ComposableArrows (Over k)ᵒᵖ 1 := e ⋙ (Over.map (ofFirstSnoc k)).op
  obtain ⟨c, l, θ, hθ, heq⟩ := exists_toInertPart (b := b) τ.hom he r
  refine P.isEquivalenceEdge_toFamily_of_eq _ (hV b c hθ) ((moritaVertex _ a i r).app _ e) ?_
  refine Eq.trans ?_ heq
  refine ComposableArrows.ext₁ rfl rfl (Prod.ext ?_ (Subsingleton.elim _ _))
  exact ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- Along the parameters the family of a choice consists of equivalences. -/
theorem isEquivalenceEdge_parameters (P : PreChoice V b) (hV : V.InvertsOverIdentities)
    (e : (moritaDomain ((MultiSimplex.snocZero n).obj k) a) _⦋1⦌)
    (he : ∃ x, e.1 = (nerve _).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op x) :
    SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (P.toFamily.app (m := op ⦋1⦌) e)) := by
  obtain ⟨x, hx⟩ := he
  let x' : (Over k)ᵒᵖ := (Over.map (ofFirstSnoc k)).op.obj
    ((x : ComposableArrows (Over ((MultiSimplex.firstIndices n).obj
      ((MultiSimplex.snocZero n).obj k)))ᵒᵖ 0).obj 0)
  let f := (SSet.stdSimplex.asOrderHom e.2.2).monotone.functor
  obtain ⟨c, c', u, hu, heq⟩ := exists_ofOverMap (b := b) x' (f.map (homOfLE (Fin.zero_le 1)))
  refine P.isEquivalenceEdge_toFamily_of_eq u (hV b u hu) e (Eq.trans ?_ heq)
  have hy : ((ofMoritaDomain k a).app (op ⦋1⦌) e : ComposableArrows (Bottom k a) 1) =
      (e.1 ⋙ (Over.map (ofFirstSnoc k)).op).prod' f := rfl
  rw [hy, hx]
  refine ComposableArrows.ext₁ rfl rfl ?_
  refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
  refine Prod.ext ?_ (Subsingleton.elim _ _)
  exact ((Over.map (ofFirstSnoc k)).op.congr_map
    ((x : ComposableArrows _ 0).map_id 0)).trans ((Over.map (ofFirstSnoc k)).op.map_id _)

/-- Every choice is a family of composite algebras when the values invert inert maps and maps over
identities and the algebras of choices with one label over a point are composite. -/
theorem isMoritaFamily (P : PreChoice V b) (hI : V.InvertsOverIdentities) (hinert : V.InvertsInert)
    (hone : ∀ (v : MultiSimplex (n + 1))
      (b : StructuredFamily (framingStructure n) 1
        (fun i ↦ ((MultiSimplex.firstIndices n).obj v i).len) ⦋0⦌)
      (P : PreChoice (m := SegalGamma.mk 1) (k := (MultiSimplex.firstIndices n).obj v) (a := ⦋0⦌)
        V b)
      (r : Fin ((v (Fin.last n)).len + 1)),
      IsCompositeAlgebra
        ((P.toFamily.transport (𝟙 _) (MultiSimplex.toSnocZero v) (𝟙 _)).atVertex r 0)) :
    IsMoritaFamily (S.gridDiagram n) P.toFamily :=
  ⟨P.isAlgebra_atVertex hinert, fun e he _ ↦ P.isEquivalenceEdge_parameters hI e he,
    fun _ f _ g i r ↦ P.isCompositeAlgebra_atVertex_of_one hone f g i r⟩

end PreChoice

end Bordism

end Canon
