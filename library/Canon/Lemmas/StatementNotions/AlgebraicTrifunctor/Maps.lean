/-
Maps of strings of arrows and their images under a trifunctor.
-/
import Canon.Lemmas.StatementNotions.AlgebraicTrifunctor.Comparison
import Canon.Lemmas.StatementNotions.SegalNerve.Push

/-!
# Maps of strings of arrows and their images under a trifunctor

A map of strings takes the cells over one string to cells over the other. So a cell of a trifunctor
that lies over one string with given arrows lies over all of them.

* `StatementNotions.AlgebraicTrifunctor.Comparison.Map`: maps of strings and of their images.
* `StatementNotions.AlgebraicTrifunctor.Comparison.Map.assoc`,
  `StatementNotions.AlgebraicTrifunctor.Comparison.Map.left`,
  `StatementNotions.AlgebraicTrifunctor.Comparison.Map.right`: the cells of a trifunctor.
-/

universe w v u x w' v' u' x' w₁ v₁ u₁ w₂ v₂ u₂ w₃ v₃ u₃

noncomputable section

open CategoryTheory AlgebraicTricategory
open Bicategory hiding idNat pasteNat
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace CategoryTheory.Pseudofunctor

variable {A : Type u₁} [Bicategory.{w₁, v₁} A] {B : Type u₂} [Bicategory.{w₂, v₂} B]
  {C : Type u₃} [Bicategory.{w₃, v₃} C]

/-- The comparison of the image of the image of an end with its image along a square. -/
theorem pushIso_pushIso (G : A ⥤ᵖ B) (H : B ⥤ᵖ C) {a o o' : A} {k : o ⟶ o'} {b b' : B}
    {c : G.obj o ⟶ b} {c' : G.obj o' ⟶ b'} {l : b ⟶ b'} (X : G.map k ≫ c' ≅ c ≫ l) {z z' : C}
    {p : H.obj b ⟶ z} {p' : H.obj b' ⟶ z'} {r : z ⟶ z'} (Y : H.map l ≫ p' ≅ p ≫ r) {x : a ⟶ o}
    {x' : a ⟶ o'} (i : x ≫ k ≅ x') :
    ((G.comp H).pushIso (p := H.map c ≫ p) (p' := H.map c' ≫ p')
          (pasteNat (H.mapSquare X) Y) i).hom ≫ (H.mapTri (Iso.refl (G.map x' ≫ c')) p').hom =
      (H.mapTri (Iso.refl (G.map x ≫ c)) p).hom ▷ r ≫ (H.pushIso Y (G.pushIso X i)).hom := by
  refine (congrArg (fun t => Iso.hom t ≫ _) (pushIso_comp G H (pasteNat (H.mapSquare X) Y)
    i)).trans (H.mapTri_pushIso X Y _ (Iso.refl _) (Iso.refl _) (G.pushIso X i) ?_).symm
  simp [pushIso, mapTri]

end CategoryTheory.Pseudofunctor

namespace StatementNotions.SegalTricategory

variable {Obj : Type u₁} {Hom : Obj → Obj → Type u} [∀ a b, Bicategory.{w, v} (Hom a b)]
  {comp : ∀ a b c : Obj, Hom a b × Hom b c ⥤ᵖ Hom a c}
  {id : ∀ a : Obj, LocallyDiscrete (Discrete PUnit.{1}) ⥤ᵖ Hom a a} {a b : Obj} {f f' : Hom a b}
  {p : f ⟶ f'} {A : Hom a b} {x : A ⟶ f} {x' : A ⟶ f'} {j : x ≫ p ≅ x'}

/-- The triangle of the left unitor at an equivalence has images for all of them. -/
theorem LeftPush.of_isEquivalence {leftUnitor : ∀ a b : Obj,
      Bicategory.Equivalence (idComp comp id a b) (Pseudofunctor.id (Hom a b))}
    {i i' : Hom a a} {ι : idObj id a ⟶ i} {ι' : idObj id a ⟶ i'} {χ : compObj comp i f ⟶ f}
    {χ' : compObj comp i' f' ⟶ f'} {γ : compHom comp ι (𝟙 f) ≫ χ ≅ lApp leftUnitor f}
    {γ' : compHom comp ι' (𝟙 f') ≫ χ' ≅ lApp leftUnitor f'} {q : i ⟶ i'} {y : ι ≫ q ≅ ι'}
    {n : χ ≫ p ≅ compHom comp q p ≫ χ'} (hx : Bicategory.IsEquivalence x)
    (h : IsPush p (leftTri leftUnitor γ x) (leftTri leftUnitor γ' x') (foldIso n.symm y j) j) :
    LeftPush γ γ' y n := by
  intro A₀ x₀ x₀' j₀
  obtain ⟨u, m, m', hm⟩ := exists_isPush hx j₀ j
  exact (((tensorTri_isPush n.symm (unitTri_isPush y) hm).comp h).of_triangleComm
    (lNat_triangleComm leftUnitor γ m) (lNat_triangleComm leftUnitor γ' m')).of_comp_left hm

/-- The triangle of the right unitor at an equivalence has images for all of them. -/
theorem right_isPush_of_isEquivalence {rightUnitor : ∀ a b : Obj,
      Bicategory.Equivalence (compId comp id a b) (Pseudofunctor.id (Hom a b))}
    {i i' : Hom b b} {ι : idObj id b ⟶ i} {ι' : idObj id b ⟶ i'} {χ : compObj comp f i ⟶ f}
    {χ' : compObj comp f' i' ⟶ f'} {δ : compHom comp (𝟙 f) ι ≫ χ ≅ rApp rightUnitor f}
    {δ' : compHom comp (𝟙 f') ι' ≫ χ' ≅ rApp rightUnitor f'} {q : i ⟶ i'} {y : ι ≫ q ≅ ι'}
    {n : χ ≫ p ≅ compHom comp p q ≫ χ'} (hx : Bicategory.IsEquivalence x)
    (h : IsPush p (rightTri rightUnitor δ x) (rightTri rightUnitor δ' x') (foldIso n.symm j y) j)
    {A₀ : Hom a b} {x₀ : A₀ ⟶ f} {x₀' : A₀ ⟶ f'} (j₀ : x₀ ≫ p ≅ x₀') :
    IsPush p (rightTri rightUnitor δ x₀) (rightTri rightUnitor δ' x₀') (foldIso n.symm j₀ y)
      j₀ := by
  obtain ⟨u, m, m', hm⟩ := exists_isPush hx j₀ j
  exact (((tensorTri_isPush n.symm hm (unitTri_isPush y)).comp h).of_triangleComm
    (rNat_triangleComm rightUnitor δ m) (rNat_triangleComm rightUnitor δ' m')).of_comp_left hm

end StatementNotions.SegalTricategory

namespace StatementNotions.AlgebraicTrifunctor.Comparison

open SegalTricategory

variable {S : AlgebraicTricategory.{w, v, u, x}} {T : AlgebraicTricategory.{w', v', u', x'}}
  {obj : S.Obj → T.Obj} {F : ∀ a b, S.Hom a b ⥤ᵖ T.Hom (obj a) (obj b)} {χ : CompComparison F}
  {ι : UnitComparison F} {n : ℕ} {v : Fin (n + 1) → S.Obj}
  {σ σ' : ArrowString S.associator S.leftUnitor S.rightUnitor v}
  {τ τ' : ArrowString T.associator T.leftUnitor T.rightUnitor fun i => obj (v i)}

/-- A map of strings of arrows, with squares between their images. -/
structure Map (c : Comparison χ ι σ τ) (c' : Comparison χ ι σ' τ') where
  /-- The map of strings in the source. -/
  source : σ.Map σ'
  /-- The 2-morphisms in the target. -/
  target {i j : Fin (n + 1)} (ij : i ≤ j) : τ.arr i j ij ⟶ τ'.arr i j ij
  /-- The comparisons of composites in the target. -/
  comp {i j k : Fin (n + 1)} (ij : i ≤ j) (jk : j ≤ k) :
    compHom T.comp (target ij) (target jk) ≫ τ'.χ ij jk ≅ τ.χ ij jk ≫ target (ij.trans jk)
  /-- The comparisons of identities in the target. -/
  unit (i : Fin (n + 1)) : idHom T.id (obj (v i)) ≫ τ'.ι i ≅ τ.ι i ≫ target le_rfl
  /-- The comparisons of the 2-morphisms. -/
  app {i j : Fin (n + 1)} (ij : i ≤ j) :
    (F (v i) (v j)).map (source.app ij) ≫ c'.app ij ≅ c.app ij ≫ target ij
  χ_comm {i j k : Fin (n + 1)} (ij : i ≤ j) (jk : j ≤ k) :
    compHom T.comp ((F (v i) (v j)).map (source.app ij)) ((F (v j) (v k)).map (source.app jk)) ◁
          (c'.χ ij jk).hom ≫
        (pasteNat (compNat T.comp (app ij) (app jk)) (comp ij jk)).hom =
      (pasteNat (χNat χ (source.app ij) (source.app jk)) (pasteNat
          ((F (v i) (v k)).mapSquare (source.χ ij jk)) (app (ij.trans jk)))).hom ≫
        (c.χ ij jk).hom ▷ target (ij.trans jk)
  ι_comm (i : Fin (n + 1)) :
    idHom T.id (obj (v i)) ◁ (c'.ι i).hom ≫ (unit i).hom =
      (pasteNat (ιNat ι (v i)) (pasteNat ((F (v i) (v i)).mapSquare (source.ι i))
        (app (le_refl i)))).hom ≫ (c.ι i).hom ▷ target (le_refl i)

/-- The comparisons of the strings in the target respect the squares of a map. -/
structure Map.IsCoherent {c : Comparison χ ι σ τ} {c' : Comparison χ ι σ' τ'} (M : c.Map c') :
    Prop where
  assoc {i j k l : Fin (n + 1)} (ij : i ≤ j) (jk : j ≤ k) (kl : k ≤ l) :
    AssocPush (τ.ω ij jk kl) (τ'.ω ij jk kl) (M.comp ij jk).symm (M.comp (ij.trans jk) kl).symm
      (M.comp jk kl).symm (M.comp ij (jk.trans kl)).symm
  left {i j : Fin (n + 1)} (ij : i ≤ j) :
    LeftPush (τ.γ ij) (τ'.γ ij) (unitIso (M.unit i)) (M.comp le_rfl ij).symm
  right {i j : Fin (n + 1)} (ij : i ≤ j) {A : T.Hom (obj (v i)) (obj (v j))}
    {x : A ⟶ τ.arr i j ij} {x' : A ⟶ τ'.arr i j ij} (e : x ≫ M.target ij ≅ x') :
    IsPush (M.target ij) (rightTri T.rightUnitor (τ.δ ij) x) (rightTri T.rightUnitor (τ'.δ ij) x')
      (foldIso (M.comp ij le_rfl) e (unitIso (M.unit j))) e

namespace Map

variable {c : Comparison χ ι σ τ} {c' : Comparison χ ι σ' τ'} (M : c.Map c')
  {i j k l : Fin (n + 1)} {ij : i ≤ j} {jk : j ≤ k} {kl : k ≤ l} {A : S.Hom (v i) (v j)}
  {B : S.Hom (v j) (v k)} {C : S.Hom (v k) (v l)} {x : A ⟶ σ.arr i j ij} {y : B ⟶ σ.arr j k jk}
  {z : C ⟶ σ.arr k l kl} {x' : A ⟶ σ'.arr i j ij} {y' : B ⟶ σ'.arr j k jk}
  {z' : C ⟶ σ'.arr k l kl} (p : x ≫ M.source.app ij ≅ x') (q : y ≫ M.source.app jk ≅ y')
  (r : z ≫ M.source.app kl ≅ z')

/-- The comparison of the image of an end with its image. -/
abbrev img : c.img ij x ≫ M.target ij ≅ c'.img ij x' :=
  (F (v i) (v j)).pushIso (M.app ij) p

/-- The triangles of the comparison of composites. -/
theorem χ_isPush : IsPush (M.target (ij.trans jk)) (c.comp ij jk x y) (c'.comp ij jk x' y')
    (foldIso (M.comp ij jk) (M.img p) (M.img q))
    (M.img (foldIso (M.source.χ ij jk) p q)) :=
  IsPush.conj ((χ _ _ _).appTri_isPush (o := (σ.arr i j ij, σ.arr j k jk))
      (o' := (σ'.arr i j ij, σ'.arr j k jk)) (k := M.source.app ij ×ₘ M.source.app jk)
      (a := (A, B)) (c.χ ij jk) (c'.χ ij jk) _ _ (M.χ_comm ij jk) (x := x ×ₘ y) (x' := x' ×ₘ y')
      (Iso.prod p q))
    (Pseudofunctor.pushIso_pushIso (prodMap (F (v i) (v j)) (F (v j) (v k))) (T.comp _ _ _)
      (a := (A, B)) (o := (σ.arr i j ij, σ.arr j k jk)) (o' := (σ'.arr i j ij, σ'.arr j k jk))
      (k := M.source.app ij ×ₘ M.source.app jk) (b := (τ.arr i j ij, τ.arr j k jk))
      (b' := (τ'.arr i j ij, τ'.arr j k jk)) (c := c.app ij ×ₘ c.app jk)
      (c' := c'.app ij ×ₘ c'.app jk) (l := M.target ij ×ₘ M.target jk)
      (Iso.prod (M.app ij) (M.app jk)) (M.comp ij jk) (x := x ×ₘ y) (x' := x' ×ₘ y')
      (Iso.prod p q))
    (Pseudofunctor.pushIso_pushIso (S.comp _ _ _) (F (v i) (v k))
      (a := (A, B)) (o := (σ.arr i j ij, σ.arr j k jk)) (o' := (σ'.arr i j ij, σ'.arr j k jk))
      (k := M.source.app ij ×ₘ M.source.app jk) (M.source.χ ij jk) (M.app (ij.trans jk))
      (x := x ×ₘ y) (x' := x' ×ₘ y') (Iso.prod p q))

/-- The triangles of the comparison of identities. -/
theorem ι_isPush (i : Fin (n + 1)) : IsPush (M.target (le_refl i)) (c.ι i) (c'.ι i)
    (unitIso (M.unit i)) (M.img (unitIso (M.source.ι i))) := by
  have h₁ : (c.ι i).hom ▷ M.target (le_refl i) ≫ (M.unit i).inv =
      (pasteNat (ιNat ι (v i)) (pasteNat ((F (v i) (v i)).mapSquare (M.source.ι i))
        (M.app (le_refl i)))).inv ≫ idHom T.id (obj (v i)) ◁ (c'.ι i).hom := by
    rw [Iso.comp_inv_eq, Category.assoc, M.ι_comm, Iso.inv_hom_id_assoc]
  have h₂ : idHom T.id (obj (v i)) ◁ (c'.ι i).hom ≫ (unitTri (τ'.ι i)).hom =
      (α_ _ _ _).inv ≫ (ιNat ι (v i)).hom ▷ ((F _ _).map (σ'.ι i) ≫ c'.app (le_refl i)) ≫
        (α_ _ _ _).hom ≫ ιApp ι (v i) ◁
          ((F _ _).mapTri (unitTri (σ'.ι i)) (c'.app (le_refl i))).hom ≫ (c'.ι i).hom := by
    have h := ιNat_triangleComm ι (c'.ι i)
    unfold TriangleComm compTri at h
    simp only [Iso.trans_hom, whiskerLeftIso_hom] at h
    rw [h, Iso.inv_hom_id_assoc]
  unfold IsPush
  simp only [unitIso, Iso.trans_hom, Iso.symm_hom]
  rw [reassoc_of% h₁, h₂]
  simp only [pasteNat, Pseudofunctor.pushIso, Pseudofunctor.mapTri, Pseudofunctor.mapSquare,
    Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂_comp,
    Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv, whiskerRightIso_inv, whiskerLeftIso_hom,
    whiskerRightIso_hom, PrelaxFunctor.map₂Iso_inv]
  simp

/-- The paths at which the cells `ω` start. -/
theorem assocStart_isPush : IsPush (M.target (ij.trans (jk.trans kl)))
    (c.assocStart ij jk kl x y z) (c'.assocStart ij jk kl x' y' z')
    (foldIso (M.comp (ij.trans jk) kl) (foldIso (M.comp ij jk) (M.img p) (M.img q)) (M.img r))
    (M.img (foldIso (M.source.χ ij (jk.trans kl)) p (foldIso (M.source.χ jk kl) q r))) :=
  (tensorTri_isPush (M.comp (ij.trans jk) kl) (M.χ_isPush p q) (IsPush.refl (M.img r))).comp
    ((M.χ_isPush (foldIso (M.source.χ ij jk) p q) r).comp
      ((F _ _).mapTri_isPush (M.app _) (M.source.assoc_isPush p q r)))

/-- The paths at which the cells `ω` end, after the associator. -/
theorem assocRest_isPush : IsPush (M.target (ij.trans (jk.trans kl)))
    (compTri (tensorTri (τ.χ ij (jk.trans kl)) (λ_ (c.img ij x)) (c.comp jk kl y z))
      (c.comp ij (jk.trans kl) x (σ.fold jk kl y z)))
    (compTri (tensorTri (τ'.χ ij (jk.trans kl)) (λ_ (c'.img ij x')) (c'.comp jk kl y' z'))
      (c'.comp ij (jk.trans kl) x' (σ'.fold jk kl y' z')))
    (foldIso (M.comp ij (jk.trans kl)) (M.img p) (foldIso (M.comp jk kl) (M.img q) (M.img r)))
    (M.img (foldIso (M.source.χ ij (jk.trans kl)) p (foldIso (M.source.χ jk kl) q r))) :=
  (tensorTri_isPush (M.comp ij (jk.trans kl)) (IsPush.refl (M.img p)) (M.χ_isPush q r)).comp
    (M.χ_isPush p (foldIso (M.source.χ jk kl) q r))

include p q r in
/-- Cells `ω` over strings. -/
theorem assoc (hM : M.IsCoherent) {t : compHom T.comp (χApp χ A B) (𝟙 ((F _ _).obj C)) ≫
      χApp χ (compObj S.comp A B) C ≫ (F _ _).map (assocApp S.associator A B C) ⟶
        assocApp T.associator ((F _ _).obj A) ((F _ _).obj B) ((F _ _).obj C) ≫
          compHom T.comp (𝟙 ((F _ _).obj A)) (χApp χ B C) ≫ χApp χ A (compObj S.comp B C)}
    (h : TriangleComm (c.assocStart ij jk kl x y z) (c.assocEnd ij jk kl x y z) t) :
    TriangleComm (c'.assocStart ij jk kl x' y' z') (c'.assocEnd ij jk kl x' y' z') t :=
  IsPush.triangleComm (M.assocStart_isPush p q r)
    ((hM.assoc ij jk kl (M.img p) (M.img q) (M.img r)).comp (M.assocRest_isPush p q r)) h

include p q r in
/-- The comparisons of a string with the associator have those of another one as their images, if
the cells `ω` lie over both strings. -/
theorem assocPush (hx : Bicategory.IsEquivalence (c.img ij x))
    (hy : Bicategory.IsEquivalence (c.img jk y)) (hz : Bicategory.IsEquivalence (c.img kl z))
    {ω : AssocCell χ A B C}
    (h : TriangleComm (c.assocStart ij jk kl x y z) (c.assocEnd ij jk kl x y z) ω.hom)
    (h' : TriangleComm (c'.assocStart ij jk kl x' y' z') (c'.assocEnd ij jk kl x' y' z') ω.hom) :
    AssocPush (τ.ω ij jk kl) (τ'.ω ij jk kl) (M.comp ij jk).symm (M.comp (ij.trans jk) kl).symm
      (M.comp jk kl).symm (M.comp ij (jk.trans kl)).symm :=
  AssocPush.of_isEquivalence (i := M.img p) (j := M.img q) (k := M.img r) hx hy hz
    (((M.assocStart_isPush p q r).of_triangleComm h h').of_comp_left (M.assocRest_isPush p q r))

/-- The paths at which the cells `γ` end. -/
theorem leftEnd_isPush : IsPush (M.target ij) (c.leftEnd ij x) (c'.leftEnd ij x')
    (foldIso (M.comp le_rfl ij) (unitIso (M.unit i)) (M.img p)) (M.img p) :=
  (tensorTri_isPush (M.comp le_rfl ij) (M.ι_isPush i) (IsPush.refl (M.img p))).comp
    ((M.χ_isPush (unitIso (M.source.ι i)) p).comp
      ((F _ _).mapTri_isPush (M.app _) (M.source.left_isPush p)))

include p in
/-- The comparisons of a string with the left unitor have those of another one as their images, if
the cells `γ` lie over both strings. -/
theorem leftPush (hx : Bicategory.IsEquivalence (c.img ij x)) {γ : LeftCell χ ι A}
    (h : TriangleComm (leftTri T.leftUnitor (τ.γ ij) (c.img ij x)) (c.leftEnd ij x) γ.hom)
    (h' : TriangleComm (leftTri T.leftUnitor (τ'.γ ij) (c'.img ij x')) (c'.leftEnd ij x')
      γ.hom) :
    LeftPush (τ.γ ij) (τ'.γ ij) (unitIso (M.unit i)) (M.comp le_rfl ij).symm :=
  LeftPush.of_isEquivalence (j := M.img p) hx
    ((M.leftEnd_isPush p).of_triangleComm (t := γ.symm) h.inv h'.inv)

include p in
/-- Cells `γ` over strings. -/
theorem left (hM : M.IsCoherent) {t : lApp T.leftUnitor ((F _ _).obj A) ⟶
      compHom T.comp (ιApp ι (v i)) (𝟙 ((F _ _).obj A)) ≫
        χApp χ (idObj S.id (v i)) A ≫ (F _ _).map (lApp S.leftUnitor A)}
    (h : TriangleComm (leftTri T.leftUnitor (τ.γ ij) (c.img ij x)) (c.leftEnd ij x) t) :
    TriangleComm (leftTri T.leftUnitor (τ'.γ ij) (c'.img ij x')) (c'.leftEnd ij x') t :=
  IsPush.triangleComm (hM.left ij (M.img p)) (M.leftEnd_isPush p) h

/-- The paths at which the cells `δ` start. -/
theorem rightStart_isPush : IsPush (M.target ij) (c.rightStart ij x) (c'.rightStart ij x')
    (foldIso (M.comp ij le_rfl) (M.img p) (unitIso (M.unit j))) (M.img p) :=
  (tensorTri_isPush (M.comp ij le_rfl) (IsPush.refl (M.img p)) (M.ι_isPush j)).comp
    ((M.χ_isPush p (unitIso (M.source.ι j))).comp
      ((F _ _).mapTri_isPush (M.app _) (M.source.right_isPush p)))

include p in
/-- The comparisons of a string with the right unitor lie over those of another one, if the cells
`δ` lie over both strings. -/
theorem right_triangleComm (hx : Bicategory.IsEquivalence (c.img ij x)) {δ : RightCell χ ι A}
    (h : TriangleComm (c.rightStart ij x) (rightTri T.rightUnitor (τ.δ ij) (c.img ij x)) δ.hom)
    (h' : TriangleComm (c'.rightStart ij x') (rightTri T.rightUnitor (τ'.δ ij) (c'.img ij x'))
      δ.hom) :
    TriangleComm (compTri (tensorTri (τ'.χ ij le_rfl) (λ_ (M.target ij)) (unitIso (M.unit j)))
        (M.comp ij le_rfl).symm)
      (rightTri T.rightUnitor (τ'.δ ij) (M.target ij)) (τ.δ ij).hom :=
  right_triangleComm_of_isPush (right_isPush_of_isEquivalence (n := (M.comp ij le_rfl).symm)
    (j := M.img p) hx ((M.rightStart_isPush p).of_triangleComm h h') (λ_ _))

include p in
/-- Cells `δ` over strings. -/
theorem right (hM : M.IsCoherent) {t : compHom T.comp (𝟙 ((F _ _).obj A)) (ιApp ι (v j)) ≫
      χApp χ A (idObj S.id (v j)) ≫ (F _ _).map (rApp S.rightUnitor A) ⟶
        rApp T.rightUnitor ((F _ _).obj A)}
    (h : TriangleComm (c.rightStart ij x) (rightTri T.rightUnitor (τ.δ ij) (c.img ij x)) t) :
    TriangleComm (c'.rightStart ij x') (rightTri T.rightUnitor (τ'.δ ij) (c'.img ij x')) t :=
  IsPush.triangleComm (M.rightStart_isPush p) (hM.right ij (M.img p)) h

end Map

end StatementNotions.AlgebraicTrifunctor.Comparison
