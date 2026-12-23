import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.AdicSheaf
import Canon.StatementNotions.WebsterWilliamson.Stalk

/-!
# Germs at the geometric points of a quotient stack

The elements of a stalk of a sheaf are the germs of its sections on étale neighbourhoods, and a germ
is zero if and only if the section vanishes near the point.
-/

open CategoryTheory Limits Opposite

noncomputable section

namespace WebsterWilliamson

open QuotientStack QuotientStack.LisseEtale GrothendieckTopology.Point

variable {k : Type} [Field k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsSeparable k F] [IsAlgClosure k F] {R : Type} [CommRing R]
  (K : Sheaf (lisseEtaleTopology S F) (ModuleCat.{0} R)) {P Q : GeometricPoint S F}

instance [IsAlgClosed F] : PreservesColimitsOfShape (Over P)ᵒᵖ (forget (ModuleCat.{0} R)) :=
  Functor.Final.preservesColimitsOfShape_of_final (FinallySmall.fromFilteredFinalModel.{0} _) _

/-- The germs at a point of the sections on an étale neighbourhood. -/
def germ (f : Q ⟶ P) : K.obj.obj (op Q.scheme) ⟶ P.toPoint.sheafFiber.obj K :=
  have : IsAlgClosed F := IsAlgClosure.isAlgClosed k
  toPresheafFiberOfIsCofiltered (Over.forget P ⋙ GeometricPoint.forget) P.exists_mem_sieve
    (Over.mk f) K.obj

theorem germ_map {Q' : GeometricPoint S F} (g : Q' ⟶ Q) (f : Q ⟶ P) (s : K.obj.obj (op Q.scheme)) :
    germ K (g ≫ f) (K.obj.map g.1.op s) = germ K f s :=
  have : IsAlgClosed F := IsAlgClosure.isAlgClosed k
  congr($(toPresheafFiberOfIsCofiltered_w (Over.forget P ⋙ GeometricPoint.forget) P.exists_mem_sieve
    (Over.homMk g : Over.mk (g ≫ f) ⟶ Over.mk f) K.obj) s)

variable {K} in
theorem germ_app {K' : Sheaf (lisseEtaleTopology S F) (ModuleCat.{0} R)} (φ : K ⟶ K') (f : Q ⟶ P)
    (s : K.obj.obj (op Q.scheme)) :
    germ K' f (φ.hom.app _ s) = P.toPoint.sheafFiber.map φ (germ K f s) :=
  have : IsAlgClosed F := IsAlgClosure.isAlgClosed k
  congr($(toPresheafFiberOfIsCofiltered_naturality (Over.forget P ⋙ GeometricPoint.forget)
    P.exists_mem_sieve φ.hom (Over.mk f)) s).symm

variable {K} in
/-- The elements of a stalk are germs of sections. -/
theorem exists_germ_eq (x : ToType (P.toPoint.sheafFiber.obj K)) :
    ∃ (Q : GeometricPoint S F) (f : Q ⟶ P) (s : K.obj.obj (op Q.scheme)), germ K f s = x := by
  have : IsAlgClosed F := IsAlgClosure.isAlgClosed k
  obtain ⟨W, s, hs⟩ := Concrete.isColimit_exists_rep _ (isColimitPresheafFiberOfIsCofilteredCocone
    (Over.forget P ⋙ GeometricPoint.forget) P.exists_mem_sieve K.obj) x
  exact ⟨W.unop.left, W.unop.hom, s, hs⟩

/-- A germ is zero if and only if the section vanishes near the point. -/
theorem germ_eq_zero_iff (f : Q ⟶ P) (s : K.obj.obj (op Q.scheme)) :
    germ K f s = 0 ↔ Weil.VanishesAt K s Q.prime := by
  have : IsAlgClosed F := IsAlgClosure.isAlgClosed k
  refine ⟨fun h ↦ ?_, fun ⟨q, g, hg, ⟨T, hT⟩, h⟩ ↦ ?_⟩
  · obtain ⟨W, a, b, h⟩ := Concrete.isColimit_exists_of_rep_eq _
      (isColimitPresheafFiberOfIsCofilteredCocone (Over.forget P ⋙ GeometricPoint.forget)
        P.exists_mem_sieve K.obj) s (0 : K.obj.obj (op Q.scheme)) (i := op (Over.mk f))
          (j := op (Over.mk f)) (h.trans (map_zero (germ K f).hom).symm)
    exact ⟨W.unop.left.scheme, a.unop.left.1, a.unop.left.2.1,
      ⟨_, GeometricPoint.comap_prime a.unop.left⟩, h.trans (map_zero _)⟩
  · obtain ⟨Q', a, b, e, -⟩ := Q.exists_lift (𝟙 _) hg T hT.symm
    rw [← germ_map K a f]
    have h' : K.obj.map a.1.op s = 0 := (congrArg (fun a ↦ K.obj.map a.op s)
      ((Category.comp_id a.1).symm.trans e)).trans ((congr($(K.obj.map_comp g.op b.op) s)).trans
        ((congrArg (K.obj.map b.op) h).trans (map_zero _)))
    rw [h', map_zero]

end WebsterWilliamson
