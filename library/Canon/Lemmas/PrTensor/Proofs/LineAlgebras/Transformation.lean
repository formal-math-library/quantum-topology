/-
The objects of a system of categories on chains as points of a collage, for all vertices of the
nerve.
-/
import Canon.Lemmas.PrTensor.Proofs.LineAlgebras.System
import Canon.Lemmas.PrTensor.Proofs.LineReadings.Chains
import Canon.Lemmas.PrTensor.Proofs.SegalPlanes.ChainPoints

/-!
# Diagrams of categories on chains are diagrams of points
-/

noncomputable section

open CategoryTheory Simplicial SSet

namespace ComparisonTheorems.TCPresentation.CatTrans

universe a v₁ v₂ u₁ u₂

variable {K : SSet.{a}} {A : CatDiagram.{a, v₁, u₁} K} {T : CatDiagram.{a, v₂, u₂} K}
  (v : K _⦋0⦌ → K _⦋0⦌) (hv : ∀ s, v s = s) (app : ∀ s, A.obj (v s) ⥤ T.obj (v s))
  (naturality : ∀ {s s' : K _⦋0⦌} (e : Edge (v s) (v s')), app s ⋙ T.map e ≅ A.map e ⋙ app s')
  (naturality_comp : ∀ {s s' s'' : K _⦋0⦌} {e : Edge (v s) (v s')} {f : Edge (v s') (v s'')}
    {g : Edge (v s) (v s'')} (t : Edge.CompStruct e f g) (x : A.obj (v s)),
    (T.comp t).hom.app ((app s).obj x) ≫ (naturality g).hom.app x =
      (T.map f).map ((naturality e).hom.app x) ≫ (naturality f).hom.app ((A.map e).obj x) ≫
        (app s'').map ((A.comp t).hom.app x))

/-- A transformation of diagrams of categories that is given at a vertex `v s` for every vertex `s`,
where `v s` is `s` in another form. -/
def ofVertices : CatTrans A T := by
  obtain rfl : v = id := funext hv
  exact ⟨app, naturality, naturality_comp⟩

/-- The functors of a transformation that is given at the vertices in another form. -/
theorem ofVertices_app {p : ∀ s, (A.obj s ⥤ T.obj s) → Prop} (h : ∀ s, p (v s) (app s))
    (s : K _⦋0⦌) : p s ((ofVertices v hv app naturality naturality_comp).app s) := by
  obtain rfl : v = id := funext hv
  exact h s

/-- The identity transformation of a diagram of categories. -/
def refl (A : CatDiagram.{a, v₁, u₁} K) : CatTrans A A where
  app s := 𝟭 (A.obj s)
  naturality e := Iso.refl (A.map e)
  naturality_comp t x := by simp

end ComparisonTheorems.TCPresentation.CatTrans

namespace BraidedDualizability.TensModel

open ComparisonTheorems.TCPresentation (CatDiagram CatTrans chain chainEdge chainMap chainMap_comp
  chainShape chainTriangle chainVertex chain_comp exists_chainEdge_eq exists_chainVertex_eq)
open PrTensor (pointDiagram restrictTo restrictTo_comp)

universe a u

variable {k : Type u} [Field k] {N r q : ℕ}

/-- An edge between chains is the restriction along its monotone map. -/
theorem chainEdge_chainMap {x : Fin (r + 1) →o Fin (N + 1)} {y : Fin (q + 1) →o Fin (N + 1)}
    (e : Edge (chainVertex.{a} x) (chainVertex y)) :
    e = (show x.comp (chainMap e) = y from chain_comp e) ▸ chainEdge x (chainMap e) := by
  obtain ⟨t, rfl, rfl⟩ := exists_chainEdge_eq e
  rfl

namespace LineCodes

variable {A : CatDiagram.{a, u, u + 1} (chainShape.{a} N)} (S : LineCodes k A) [S.IsSegal]
  [S.IsCocontinuous] (hA : A.IsCoherent)

/-- The collage of a diagram of categories on chains. -/
abbrev collage : Collage k (Fin (N + 1)) :=
  (S.system hA).collage

/-- The objects over a chain as points of the collage. -/
def toPoint (x : Fin (r + 1) →o Fin (N + 1)) :
    A.obj (chainVertex x) ⥤ CollagePoint ((S.collage hA).restrict x) :=
  (S.system hA).pointFunctor x

/-- The point of a restriction, for a restriction to a given chain. -/
def toPointIso {x : Fin (r + 1) →o Fin (N + 1)} {y : Fin (q + 1) →o Fin (N + 1)}
    (t : Fin (q + 1) →o Fin (r + 1)) (h : x.comp t = y)
    (e : Edge (chainVertex.{a} x) (chainVertex y)) (he : e = h ▸ chainEdge x t) :
    S.toPoint hA x ⋙ restrictTo (S.collage hA) t h ≅ A.map e ⋙ S.toPoint hA y := by
  subst h
  subst he
  exact (S.system hA).restrictIso x t

/-- The cells of the point of an object are those of the object. -/
def toPointCellIso (x : Fin (r + 1) →o Fin (N + 1)) {i j : Fin (r + 1)} (h : i ≤ j) :
    S.toPoint hA x ⋙ CollagePoint.cellFunctor ((S.collage hA).restrict x) i j h ≅ S.step x h :=
  NatIso.ofComponents (fun V => (((S.system hA).presents V).iso (chain₁ h)).symm) fun _ =>
    (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (Iso.hom_inv_id _)).trans (Category.comp_id _))))

/-- The points of restrictions are compatible with composition. -/
theorem toPointIso_comp {p : ℕ} {x : Fin (r + 1) →o Fin (N + 1)} {y : Fin (q + 1) →o Fin (N + 1)}
    {z : Fin (p + 1) →o Fin (N + 1)} {a : Fin (q + 1) →o Fin (r + 1)} (h : x.comp a = y)
    {b : Fin (p + 1) →o Fin (q + 1)} (h' : y.comp b = z) {c : Fin (p + 1) →o Fin (r + 1)}
    (hc : a.comp b = c) (h'' : x.comp c = z) {e : Edge (chainVertex.{a} x) (chainVertex y)}
    (he : e = h ▸ chainEdge x a) {f : Edge (chainVertex.{a} y) (chainVertex z)}
    (hf : f = h' ▸ chainEdge y b) {g : Edge (chainVertex.{a} x) (chainVertex z)}
    (hg : g = h'' ▸ chainEdge x c) (t : Edge.CompStruct e f g) (V : A.obj (chainVertex x)) :
    (eqToIso (restrictTo_comp (S.collage hA) h h' hc h'')).hom.app ((S.toPoint hA x).obj V) ≫
        (S.toPointIso hA c h'' g hg).hom.app V =
      (restrictTo (S.collage hA) b h').map ((S.toPointIso hA a h e he).hom.app V) ≫
        (S.toPointIso hA b h' f hf).hom.app ((A.map e).obj V) ≫
          (S.toPoint hA z).map ((A.comp t).hom.app V) := by
  subst h hc h'
  subst he hf hg
  obtain rfl : t = chainTriangle x a b := Edge.CompStruct.ext (InfinityCat.nerve_ext_two
    (t.d₂.trans (chainTriangle x a b).d₂.symm) (t.d₀.trans (chainTriangle x a b).d₀.symm))
  exact (Category.id_comp _).trans ((S.system hA).restrictIso_comp V a b).symm

/-- The objects over all chains as points of the collage. -/
def trans : CatTrans A (pointDiagram (S.collage hA)) :=
  CatTrans.ofVertices (fun s => chainVertex (chain s))
    (fun s => by obtain ⟨r, x, rfl⟩ := exists_chainVertex_eq s; rfl)
    (fun s => S.toPoint hA (chain s))
    (fun e => S.toPointIso hA (chainMap e) (chain_comp e) e (chainEdge_chainMap e))
    fun t V => S.toPointIso_comp hA _ _ (chainMap_comp t) _ _ _ _ t V

/-- What holds for the functors to the points over the chains holds for the transformation. -/
theorem trans_app {p : ∀ s : (chainShape.{a} N) _⦋0⦌,
      (A.obj s ⥤ (pointDiagram (S.collage hA)).obj s) → Prop}
    (h : ∀ s : (chainShape.{a} N) _⦋0⦌, p (chainVertex (chain s)) (S.toPoint hA (chain s)))
    (s : (chainShape.{a} N) _⦋0⦌) : p s ((S.trans hA).app s) :=
  CatTrans.ofVertices_app _ _ _ _
    (fun t V => S.toPointIso_comp hA _ _ (chainMap_comp t) _ _ _ _ t V) h s

end LineCodes

end BraidedDualizability.TensModel
