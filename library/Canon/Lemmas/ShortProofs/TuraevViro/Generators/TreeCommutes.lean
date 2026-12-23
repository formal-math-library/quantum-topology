/-
Comparisons of pieces which commute with the associator, the braiding and the twist.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Generators.LinearGenerators
import Canon.Lemmas.ShortProofs.TuraevViro.Pieces.Contexts

/-!
# The three cells through trees of morphisms

Let the pieces of the pants of a system be identified with morphisms of `C`, and let a comparison
with the system of values in linear categories extend this identification.  If the pieces of the
two trees and of the exchanged pants have values in `C` which send glued pieces to composites and
on which the actions are the associator, the braiding and the twist of `C`, then the comparison
commutes with the three cells.

## Main results

* `ShortProofs.TuraevViroExtended.Pieces.commutes_alpha`, `commutes_beta`, `commutes_theta`: the
  three cells.
-/

open CategoryTheory Bicategory MonoidalCategory BordismPresentation
open CategoryTheory.FinSemisimpleLinCat CategoryTheory.FinSemisimpleLinCat.DeligneSymMonBicat
open scoped CategoryTheory.Prod

universe w v v' u' u

noncomputable section

namespace ShortProofs.TuraevViroExtended.Pieces

namespace PieceSystem

variable {G₀ : Type u} {G₁ : FreeMonoidalCategory G₀ → FreeMonoidalCategory G₀ → Type u}
  {I : Type u} {k : Type*} [CommRing k]
  {G₂ : ∀ {a b : FreeMonoidalCategory G₀}, BinarySentence G₁ a b → BinarySentence G₁ a b → Type u}
  {S : PieceSystem.{v} I k G₂} {a b b' c : FreeMonoidalCategory G₀}

/-- Linear maps out of a composite after an identity beside a sentence agree when they agree on
the vectors glued to the unions with its vector. -/
theorem IsSpanned.ext_glue_id_tensor (hS : S.IsSpanned) {g : BinarySentence G₁ b b'}
    {f : BinarySentence G₁ (a.tensor b') c} {X : WordColour I a} {X' : WordColour I b}
    {Y : WordColour I c} {M : Type*} [AddCommGroup M] [Module k M]
    {L L' : S.space (f.comp ((BinarySentence.id a).tensor g)) (X, X') Y →ₗ[k] M}
    (h : ∀ z v w, L (S.glue f ((BinarySentence.id a).tensor g) (X, X') (X, z) Y
        (S.union (BinarySentence.id a) g X X X' z (S.symVec (.id a) X) v) w) =
      L' (S.glue f ((BinarySentence.id a).tensor g) (X, X') (X, z) Y
        (S.union (BinarySentence.id a) g X X X' z (S.symVec (.id a) X) v) w)) : L = L' := by
  refine S.ext_glue fun z u w => ?_
  obtain ⟨z₁, z₂⟩ := z
  refine LinearMap.congr_fun (S.ext_union (L := L ∘ₗ (S.glue f ((BinarySentence.id a).tensor g) (X, X') (z₁, z₂) Y).flip w)
    (L' := L' ∘ₗ (S.glue f ((BinarySentence.id a).tensor g) (X, X') (z₁, z₂) Y).flip w) fun e v => ?_) u
  by_cases hz : X = z₁
  · subst hz
    obtain ⟨r, rfl⟩ := hS.sym_eq_smul (.id a) X e
    let T := (S.glue f ((BinarySentence.id a).tensor g) (X, X') (X, z₂) Y).flip w ∘ₗ
      (S.union (BinarySentence.id a) g X X X' z₂).flip v
    exact ((L ∘ₗ T).map_smul r _).trans
      ((congrArg (r • ·) (h z₂ v w)).trans ((L' ∘ₗ T).map_smul r _).symm)
  · simp [hS.sym_eq_zero (.id a) X z₁ e hz]

/-- The same for an identity on the other side. -/
theorem IsSpanned.ext_glue_tensor_id (hS : S.IsSpanned) {g : BinarySentence G₁ b b'}
    {f : BinarySentence G₁ (b'.tensor a) c} {X : WordColour I a} {X' : WordColour I b}
    {Y : WordColour I c} {M : Type*} [AddCommGroup M] [Module k M]
    {L L' : S.space (f.comp (g.tensor (BinarySentence.id a))) (X', X) Y →ₗ[k] M}
    (h : ∀ z v w, L (S.glue f (g.tensor (BinarySentence.id a)) (X', X) (z, X) Y
        (S.union g (BinarySentence.id a) X' z X X v (S.symVec (.id a) X)) w) =
      L' (S.glue f (g.tensor (BinarySentence.id a)) (X', X) (z, X) Y
        (S.union g (BinarySentence.id a) X' z X X v (S.symVec (.id a) X)) w)) : L = L' := by
  refine S.ext_glue fun z u w => ?_
  obtain ⟨z₁, z₂⟩ := z
  refine LinearMap.congr_fun (S.ext_union (L := L ∘ₗ (S.glue f (g.tensor (BinarySentence.id a)) (X', X) (z₁, z₂) Y).flip w)
    (L' := L' ∘ₗ (S.glue f (g.tensor (BinarySentence.id a)) (X', X) (z₁, z₂) Y).flip w) fun v e => ?_) u
  by_cases hz : X = z₂
  · subst hz
    obtain ⟨r, rfl⟩ := hS.sym_eq_smul (.id a) X e
    let T := (S.glue f (g.tensor (BinarySentence.id a)) (X', X) (z₁, X) Y).flip w ∘ₗ
      S.union g (BinarySentence.id a) X' z₁ X X v
    exact ((L ∘ₗ T).map_smul r _).trans
      ((congrArg (r • ·) (h z₁ v w)).trans ((L' ∘ₗ T).map_smul r _).symm)
  · simp [hS.sym_eq_zero (.id a) X z₂ e hz]

end PieceSystem

variable {k : Type w} [Field k] {V : DeligneSymMonBicat.{w, v, u'} k}
  {D : ModularObjectData V.toSymMonBicat} {C : Type u'} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] {E : C ≌ dataCat V D} [E.functor.Additive]
  [E.functor.Linear k]
  {μ : ∀ X Y : C, E.functor.obj (X ⊗ Y) ≅
    V.mulObj (dataMul V D) (E.functor.obj X) (E.functor.obj Y)}
  {I : Type u} {W : I → C}
  {hc : ∀ g : PUnit.{u + 1}, IsSimpleFamily k (dataColour V D E W g)}
  {S : PieceSystem.{v'} I k CylinderCell.{u}}
  (φ : WordIso S (linearSystem V (fun _ => dataCat V D) (dataHom.{_, _, _, u} D)
    (dataColour V D E W) (fun c : CylinderCell _ _ => dataHom₂ D c.1) hc))
  (P : ∀ i j y : I, S.space RibbonGen₁.m (i, j) y →ₗ[k] (W y ⟶ W i ⊗ W j))
  (hP : ∀ (i j y : I) (v : S.space RibbonGen₁.m (i, j) y),
    mulPiece V D E μ W i j y (φ.equiv RibbonGen₁.m (i, j) y v) = P i j y v)
  (hμ : ∀ {X X' Y Y' : C} (f : X ⟶ X') (g : Y ⟶ Y'),
    E.functor.map (f ⊗ₘ g) ≫ (μ X' Y').hom =
      (μ X Y).hom ≫ V.mulHom (dataMul V D) (E.functor.map f) (E.functor.map g))
  (hS : S.IsSpanned)

include hP in
/-- A piece of the pants read through the tree is its morphism. -/
theorem equiv_comp_mulTree (i j y : I) (v : S.space RibbonGen₁.m (i, j) y) :
    φ.equiv RibbonGen₁.m (i, j) y v ≫ (mulTree V D E μ W i j).hom = E.functor.map (P i j y v) :=
  (map_mulPiece V D E μ W _).symm.trans (congrArg E.functor.map (hP i j y v))

include hP hμ in
/-- The pieces of the tree with the left pair glued first read as composites. -/
theorem equiv_glue_comp_leftTree (i j l z y : I) (v : S.space RibbonGen₁.m (i, j) z)
    (w : S.space RibbonGen₁.m (z, l) y) :
    φ.equiv (RibbonGen₁.m.comp (RibbonGen₁.m.tensor (RibbonGen₁.one RibbonGen₁.A))) ((i, j), l) y
        (S.glue RibbonGen₁.m (RibbonGen₁.m.tensor (RibbonGen₁.one RibbonGen₁.A)) ((i, j), l)
          (z, l) y (S.union RibbonGen₁.m (RibbonGen₁.one RibbonGen₁.A) (i, j) z l l v
            (S.symVec (.id RibbonGen₁.A) l)) w) ≫ (leftTree V D E μ W i j l).hom =
      E.functor.map (P z l y w ≫ (P i j z v ⊗ₘ 𝟙 (W l))) := by
  refine (congrArg (· ≫ _) ((φ.equiv_glue ..).trans (congrArg
    (fun u => pieceGlue V (fun _ => dataCat V D) (dataHom D) (dataColour V D E W) RibbonGen₁.m
      (RibbonGen₁.m.tensor (RibbonGen₁.one RibbonGen₁.A)) ((i, j), l) (z, l) y u
      (φ.equiv RibbonGen₁.m (z, l) y w))
    ((φ.equiv_union ..).trans (congrArg (pieceUnion V (fun _ => dataCat V D) (dataHom D)
      (dataColour V D E W) RibbonGen₁.m (RibbonGen₁.one RibbonGen₁.A) (i, j) z l l
      (φ.equiv RibbonGen₁.m (i, j) z v)) (φ.iso_symVec (.id RibbonGen₁.A) l)))))).trans ?_
  exact glue_comp_leftTree V D E μ W hμ _ _ (equiv_comp_mulTree φ P hP i j z v)
    (equiv_comp_mulTree φ P hP z l y w)

include hP hμ in
/-- The pieces of the tree with the right pair glued first read as composites. -/
theorem equiv_glue_comp_rightTree (i j l z y : I) (v : S.space RibbonGen₁.m (j, l) z)
    (w : S.space RibbonGen₁.m (i, z) y) :
    φ.equiv ((RibbonGen₁.m.comp ((RibbonGen₁.one RibbonGen₁.A).tensor
        RibbonGen₁.m)).comp RibbonGen₁.a) ((i, j), l) y
      (S.glue (RibbonGen₁.m.comp ((RibbonGen₁.one RibbonGen₁.A).tensor RibbonGen₁.m))
        RibbonGen₁.a ((i, j), l) (i, (j, l)) y
        (S.symVec (.assoc RibbonGen₁.A RibbonGen₁.A RibbonGen₁.A) ((i, j), l))
        (S.glue RibbonGen₁.m ((RibbonGen₁.one RibbonGen₁.A).tensor RibbonGen₁.m) (i, (j, l))
          (i, z) y
          (S.union (RibbonGen₁.one RibbonGen₁.A) RibbonGen₁.m i i (j, l) z
            (S.symVec (.id RibbonGen₁.A) i) v) w)) ≫ (rightTree V D E μ W i j l).hom =
      E.functor.map (P i z y w ≫ (𝟙 (W i) ⊗ₘ P j l z v)) := by
  refine (congrArg (· ≫ _) ((φ.equiv_glue ..).trans (congrArg₂
    (fun a u => pieceGlue V (fun _ => dataCat V D) (dataHom D) (dataColour V D E W)
      (RibbonGen₁.m.comp ((RibbonGen₁.one RibbonGen₁.A).tensor RibbonGen₁.m)) RibbonGen₁.a
      ((i, j), l) (i, (j, l)) y a u) (φ.iso_symVec (.assoc RibbonGen₁.A RibbonGen₁.A RibbonGen₁.A) ((i, j), l))
    ((φ.equiv_glue ..).trans (congrArg
      (fun u => pieceGlue V (fun _ => dataCat V D) (dataHom D) (dataColour V D E W) RibbonGen₁.m
        ((RibbonGen₁.one RibbonGen₁.A).tensor RibbonGen₁.m) (i, (j, l)) (i, z) y u
        (φ.equiv RibbonGen₁.m (i, z) y w))
      ((φ.equiv_union ..).trans (congrArg (fun u => pieceUnion V (fun _ => dataCat V D)
        (dataHom D) (dataColour V D E W) (RibbonGen₁.one RibbonGen₁.A) RibbonGen₁.m i i (j, l) z u
        (φ.equiv RibbonGen₁.m (j, l) z v)) (φ.iso_symVec (.id RibbonGen₁.A) i)))))))).trans ?_
  exact glue_comp_rightTree V D E μ W hμ _ _ (equiv_comp_mulTree φ P hP j l z v)
    (equiv_comp_mulTree φ P hP i z y w)

include hP in
/-- The pieces of the pants after the exchange of the legs read as pieces of the pants. -/
theorem equiv_glue_comp_swapTree (i j y : I) (v : S.space RibbonGen₁.m (j, i) y) :
    φ.equiv (RibbonGen₁.m.comp RibbonGen₁.σ) (i, j) y
        (S.glue RibbonGen₁.m RibbonGen₁.σ (i, j) (j, i) y
          (S.symVec (.braid RibbonGen₁.A RibbonGen₁.A) (i, j)) v) ≫
      (swapTree V D E μ W i j).hom = E.functor.map (P j i y v) := by
  refine (congrArg (· ≫ _) ((φ.equiv_glue ..).trans (congrArg
    (fun a => pieceGlue V (fun _ => dataCat V D) (dataHom D) (dataColour V D E W) RibbonGen₁.m
      RibbonGen₁.σ (i, j) (j, i) y a (φ.equiv RibbonGen₁.m (j, i) y v))
    (φ.iso_symVec (.braid RibbonGen₁.A RibbonGen₁.A) (i, j))))).trans ?_
  exact (glue_comp_swapTree V D E μ W _).trans (equiv_comp_mulTree φ P hP j i y v)

include hP hμ hS in
/-- **The associator.** -/
theorem commutes_alpha
    (hα : ∀ X Y Z : C, E.functor.map (α_ X Y Z).hom ≫ (μ X (Y ⊗ Z)).hom ≫
        V.mulHom (dataMul V D) (𝟙 (E.functor.obj X)) (μ Y Z).hom =
      (μ (X ⊗ Y) Z).hom ≫ V.mulHom (dataMul V D) (μ X Y).hom (𝟙 (E.functor.obj Z)) ≫
        (V.assocObj (dataMul V D) D.assoc (E.functor.obj X) (E.functor.obj Y)
          (E.functor.obj Z)).hom)
    (R : ∀ i j l y : I, S.space ((RibbonGen₁.m.comp ((RibbonGen₁.one RibbonGen₁.A).tensor
        RibbonGen₁.m)).comp RibbonGen₁.a) ((i, j), l) y →ₗ[k] (W y ⟶ W i ⊗ (W j ⊗ W l)))
    (hR : ∀ (i j l z y : I) (v : S.space RibbonGen₁.m (j, l) z) (w : S.space RibbonGen₁.m (i, z) y),
      R i j l y (S.glue (RibbonGen₁.m.comp ((RibbonGen₁.one RibbonGen₁.A).tensor
            RibbonGen₁.m)) RibbonGen₁.a ((i, j), l) (i, (j, l)) y
          (S.symVec (.assoc RibbonGen₁.A RibbonGen₁.A RibbonGen₁.A) ((i, j), l))
          (S.glue RibbonGen₁.m ((RibbonGen₁.one RibbonGen₁.A).tensor RibbonGen₁.m) (i, (j, l))
            (i, z) y
            (S.union (RibbonGen₁.one RibbonGen₁.A) RibbonGen₁.m i i (j, l) z
              (S.symVec (.id RibbonGen₁.A) i) v) w)) =
        P i z y w ≫ (𝟙 (W i) ⊗ₘ P j l z v))
    (hact : ∀ (i j l z y : I) (v : S.space RibbonGen₁.m (i, j) z)
        (w : S.space RibbonGen₁.m (z, l) y),
      R i j l y (S.act (Paragraph.ofGen (G₂ := CylinderCell.{u}) ⟨.alpha, .alpha⟩) ((i, j), l) y
          (S.glue RibbonGen₁.m (RibbonGen₁.m.tensor (RibbonGen₁.one RibbonGen₁.A)) ((i, j), l)
            (z, l) y
            (S.union RibbonGen₁.m (RibbonGen₁.one RibbonGen₁.A) (i, j) z l l v
              (S.symVec (.id RibbonGen₁.A) l)) w)) =
        P z l y w ≫ (P i j z v ⊗ₘ 𝟙 (W l)) ≫ (α_ (W i) (W j) (W l)).hom) :
    φ.Commutes (Paragraph.ofGen (G₂ := CylinderCell.{u}) ⟨.alpha, .alpha⟩) := by
  rintro ⟨⟨i, j⟩, l⟩ y v
  let T := (treePiece V D E W (rightTree V D E μ W i j l) y).toLinearMap
  let G := S.glue (RibbonGen₁.m.comp ((RibbonGen₁.one RibbonGen₁.A).tensor RibbonGen₁.m))
    RibbonGen₁.a ((i, j), l) (i, (j, l)) y
    (S.symVec (.assoc RibbonGen₁.A RibbonGen₁.A RibbonGen₁.A) ((i, j), l))
  let F := (φ.equiv ((RibbonGen₁.m.comp ((RibbonGen₁.one RibbonGen₁.A).tensor
    RibbonGen₁.m)).comp RibbonGen₁.a) ((i, j), l) y).toLinearMap
  have hval : T ∘ₗ F = R i j l y :=
    hS.ext_glue_sym _ fun w => LinearMap.congr_fun (hS.ext_glue_id_tensor
      (L := (T ∘ₗ F) ∘ₗ G) (L' := R i j l y ∘ₗ G) fun z v w => E.functor.map_injective
        ((map_treePiece V D E W _ _).trans
          ((equiv_glue_comp_rightTree φ P hP hμ i j l z y v w).trans
            (congrArg E.functor.map (hR i j l z y v w).symm)))) w
  let A := (linearSystem V (fun _ => dataCat V D) (dataHom.{_, _, _, u} D) (dataColour V D E W)
    (fun c : CylinderCell _ _ => dataHom₂ D c.1) hc).act
      (Paragraph.ofGen (G₂ := CylinderCell.{u}) ⟨.alpha, .alpha⟩) ((i, j), l) y
  let F' := (φ.equiv (RibbonGen₁.m.comp (RibbonGen₁.m.tensor (RibbonGen₁.one RibbonGen₁.A)))
    ((i, j), l) y).toLinearMap
  have hcell : R i j l y ∘ₗ
      S.act (Paragraph.ofGen (G₂ := CylinderCell.{u}) ⟨.alpha, .alpha⟩) ((i, j), l) y =
      T ∘ₗ A ∘ₗ F' :=
    hS.ext_glue_tensor_id fun z v w => E.functor.map_injective
      (((congrArg E.functor.map ((hact i j l z y v w).trans (Category.assoc _ _ _).symm)).trans
        (E.functor.map_comp _ _)).trans
        ((((congrArg (· ≫ _) (equiv_glue_comp_leftTree φ P hP hμ i j l z y v w).symm).trans
          (Category.assoc _ _ _)).trans (act_alpha_comp_rightTree V D E μ W hα _).symm).trans
          (map_treePiece V D E W _ _).symm))
  exact (treePiece V D E W (rightTree V D E μ W i j l) y).injective
    ((LinearMap.congr_fun hval _).trans (LinearMap.congr_fun hcell v))

include hP hS in
/-- **The braiding.** -/
theorem commutes_beta [BraidedCategory C]
    (hβ : ∀ X Y : C, E.functor.map (β_ X Y).hom ≫ (μ Y X).hom =
      (μ X Y).hom ≫ (V.braidObj (dataMul V D) D.braid (E.functor.obj X) (E.functor.obj Y)).hom)
    (R : ∀ i j y : I, S.space (RibbonGen₁.m.comp RibbonGen₁.σ) (i, j) y →ₗ[k]
      (W y ⟶ W j ⊗ W i))
    (hR : ∀ (i j y : I) (v : S.space RibbonGen₁.m (j, i) y),
      R i j y (S.glue RibbonGen₁.m RibbonGen₁.σ (i, j) (j, i) y
        (S.symVec (.braid RibbonGen₁.A RibbonGen₁.A) (i, j)) v) = P j i y v)
    (hact : ∀ (i j y : I) (v : S.space RibbonGen₁.m (i, j) y),
      R i j y (S.act (Paragraph.ofGen (G₂ := CylinderCell.{u}) ⟨.beta, .beta⟩) (i, j) y v) =
        P i j y v ≫ (β_ (W i) (W j)).hom) :
    φ.Commutes (Paragraph.ofGen (G₂ := CylinderCell.{u}) ⟨.beta, .beta⟩) := by
  rintro ⟨i, j⟩ y v
  let T := (treePiece V D E W (swapTree V D E μ W i j) y).toLinearMap
  let F := (φ.equiv (RibbonGen₁.m.comp RibbonGen₁.σ) (i, j) y).toLinearMap
  have hval : T ∘ₗ F = R i j y :=
    hS.ext_glue_sym _ fun w => E.functor.map_injective ((map_treePiece V D E W _ _).trans
      ((equiv_glue_comp_swapTree φ P hP i j y w).trans
        (congrArg E.functor.map (hR i j y w).symm)))
  refine (treePiece V D E W (swapTree V D E μ W i j) y).injective
    ((LinearMap.congr_fun hval _).trans (E.functor.map_injective ?_))
  refine Eq.trans ?_ ((map_treePiece V D E W _ _).trans
    (act_beta_comp_swapTree V D E μ W hβ _)).symm
  exact ((congrArg E.functor.map (hact i j y v)).trans (E.functor.map_comp _ _)).trans
    ((congrArg (· ≫ _) (equiv_comp_mulTree φ P hP i j y v).symm).trans (Category.assoc _ _ _))

include hS in
omit [MonoidalCategory C] [E.functor.Additive] in
/-- **The twist.** -/
theorem commutes_theta {θ : 𝟭 C ≅ 𝟭 C}
    (hθ : ∀ X : C, E.functor.map (θ.hom.app X) =
      (appIso (C := dataCat V D) (D := dataCat V D) D.twist (E.functor.obj X)).hom)
    (t : I → k) (ht : ∀ i, θ.hom.app (W i) = t i • 𝟙 (W i))
    (hact : ∀ i, S.act (Paragraph.ofGen (G₂ := CylinderCell.{u}) ⟨.theta, .theta⟩) i i
        (S.symVec (.id RibbonGen₁.A) i) = t i • S.symVec (.id RibbonGen₁.A) i) :
    φ.Commutes (Paragraph.ofGen (G₂ := CylinderCell.{u}) ⟨.theta, .theta⟩) := by
  intro i y v
  let T := linearSystem V (fun _ => dataCat V D) (dataHom.{_, _, _, u} D) (dataColour V D E W)
    (fun c : CylinderCell _ _ => dataHom₂ D c.1) hc
  let p : Paragraph CylinderCell.{u} _ _ := Paragraph.ofGen (G₂ := CylinderCell.{u}) ⟨.theta, .theta⟩
  let F := (φ.equiv (RibbonGen₁.one RibbonGen₁.A) i y).toLinearMap
  refine LinearMap.congr_fun (f := F ∘ₗ S.act p i y) (g := T.act p i y ∘ₗ F)
    (LinearMap.ext fun x => ?_) v
  by_cases hy : i = y
  · subst hy
    obtain ⟨r, rfl⟩ := hS.sym_eq_smul (.id RibbonGen₁.A) i x
    refine ((F ∘ₗ S.act p i i).map_smul r _).trans (Eq.trans ?_
      ((T.act p i i ∘ₗ F).map_smul r _).symm)
    refine congrArg (r • ·) ?_
    refine (((congrArg F (hact i)).trans (F.map_smul _ _)).trans
      (congrArg (t i • ·) (φ.iso_symVec (.id RibbonGen₁.A) i))).trans ?_
    refine Eq.trans ?_ ((congrArg (T.act p i i) (φ.iso_symVec (.id RibbonGen₁.A) i)).trans
      (act_theta V D E W θ hθ _)).symm
    refine Eq.symm ((congrArg (fun f => 𝟙 (E.functor.obj (W i)) ≫ f)
      ((congrArg E.functor.map (ht i)).trans
        ((E.functor.map_smul _ _).trans (congrArg (t i • ·) (E.functor.map_id _))))).trans ?_)
    exact Category.id_comp _
  · have hx := hS.sym_eq_zero (.id RibbonGen₁.A) i y x hy
    exact (congrArg _ hx).trans ((map_zero _).trans ((congrArg _ hx).trans (map_zero _)).symm)

end ShortProofs.TuraevViroExtended.Pieces

end
