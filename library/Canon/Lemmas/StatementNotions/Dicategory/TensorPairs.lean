/-
Isomorphisms with tensor products, for pairs and for composites of 1-cells.
-/
import Canon.Lemmas.StatementNotions.Dicategory.TensorTwo

/-!
# Isomorphisms with tensor products, for pairs

Two isomorphisms with tensor products that agree in a third category form one of pairs. In a
dicategory object in symmetric monoidal categories, composition of 1-cells is a symmetric monoidal
functor on pairs, so isomorphisms of composable 1-cells with tensor products compose.

## Main definitions

* `StatementNotions.Smc.pairTensorIso`: the isomorphism of pairs.
* `StatementNotions.HomBicategory.hcompTensorIso`: the isomorphism of composites.
* `StatementNotions.HomBicategory.pairTensorOneIso`: two composable tensor products of 1-morphisms, as
  a tensor product of pairs.
-/

universe u v

noncomputable section

open CategoryTheory MonoidalCategory FieldTheoryResults FieldTheoryResults.ConcreteTwoCategory FieldTheoryResults.Dicategory

namespace StatementNotions

attribute [local instance] Smc.monoidal Smc.symmetric Smc.braided

namespace Smc

variable {X Y Z : smc.{u, v}.Obj}

variable {f : X ⟶ Y} {g : Z ⟶ Y} [IsIsofibration g.toFunctor] {x a b : (pullback f g).carrier}
  (e : (fst f g).toFunctor.obj x ≅ (fst f g).toFunctor.obj a ⊗ (fst f g).toFunctor.obj b)
  (e' : (snd f g).toFunctor.obj x ≅ (snd f g).toFunctor.obj a ⊗ (snd f g).toFunctor.obj b)

variable {e e'} in
/-- Isomorphisms with tensor products that agree in `Y` still do so after the comparisons of tensor
products of the projections. -/
theorem isEqUpTo_map_trans_tensorator
    (w : IsEqUpTo (mapTensorIso f e).hom (mapTensorIso g e').hom) :
    IsEqUpTo (f.toFunctor.map (e ≪≫ tensorator (fst f g) a b).hom)
      (g.toFunctor.map (e' ≪≫ tensorator (snd f g) a b).hom) := by
  rw [Iso.trans_hom, Iso.trans_hom, f.toFunctor.map_comp, g.toFunctor.map_comp,
    ← mapTensorIso_hom_tensorator, ← mapTensorIso_hom_tensorator]
  exact isEqUpTo_assoc w (isEqUpTo_tensorator_comp (pullback_square f g) a b)

/-- Two isomorphisms with tensor products that agree in `Y`, as an isomorphism of pairs. -/
def pairTensorIso (w : IsEqUpTo (mapTensorIso f e).hom (mapTensorIso g e').hom) : x ≅ a ⊗ b :=
  StrictPullback.isoMk (e ≪≫ tensorator (fst f g) a b) (e' ≪≫ tensorator (snd f g) a b)
    ((isEqUpTo_map_trans_tensorator w).comm _ _)

end Smc

namespace HomBicategory

open CellClasses Smc

variable {C : Dicategory smc.{u, v}}

/-- Isomorphisms of composable 1-cells with tensor products, as an isomorphism of the composite with
the tensor product of the composites. -/
def hcompTensorIso {x x' p p' q q' : C.C₁.carrier} (e : x ≅ p ⊗ q) (e' : x' ≅ p' ⊗ q')
    (hx : C.tgt₀ x = C.src₀ x') (hp : C.tgt₀ p = C.src₀ p') (hq : C.tgt₀ q = C.src₀ q')
    (w : IsEqUpTo (mapTensorIso C.t₀ e).hom (mapTensorIso C.s₀ e').hom) :
    C.compH x x' hx ≅ C.compH p p' hp ⊗ C.compH q q' hq :=
  mapTensorIso C.hcomp
    (pairTensorIso (x := ⟨x, x', hx⟩) (a := ⟨p, p', hp⟩) (b := ⟨q, q', hq⟩) e e' w)

variable {a a' a'' b b' b'' : C.C₀.carrier}

/-- The isomorphisms of consecutive tensor products agree. -/
theorem isEqUpTo_tensorOneIso (D : HomBicategory C a a') (D' : HomBicategory C a' a'')
    (E : HomBicategory C b b') (E' : HomBicategory C b' b'') :
    IsEqUpTo (mapTensorIso C.t₀ (tensorOneIso D E)).hom
      (mapTensorIso C.s₀ (tensorOneIso D' E')).hom :=
  isEqUpTo_of_isEqToHom (isEqToHom_tensorOneIso_target D E) (isEqToHom_tensorOneIso_source D' E')
    (composable (tensorOne D E) (tensorOne D' E'))

/-- Two composable tensor products of 1-morphisms, as a tensor product of pairs of 1-cells. -/
def pairTensorOneIso (D : HomBicategory C a a') (D' : HomBicategory C a' a'')
    (E : HomBicategory C b b') (E' : HomBicategory C b' b'') :
    (⟨(tensorOne D E).1, (tensorOne D' E').1, composable _ _⟩ : C.H.carrier) ≅
      (⟨D.1, D'.1, composable D D'⟩ : C.H.carrier) ⊗ ⟨E.1, E'.1, composable E E'⟩ :=
  pairTensorIso (tensorOneIso D E) (tensorOneIso D' E') (isEqUpTo_tensorOneIso D D' E E')

/-- The composite of two tensor products of 1-morphisms, as the tensor product of the composites of
the 1-cells. -/
def hcompTensorOneIso (D : HomBicategory C a a') (D' : HomBicategory C a' a'')
    (E : HomBicategory C b b') (E' : HomBicategory C b' b'') :
    (hcomp (tensorOne D E) (tensorOne D' E')).1 ≅ (hcomp D D').1 ⊗ (hcomp E E').1 :=
  hcompTensorIso (tensorOneIso D E) (tensorOneIso D' E') (composable _ _) (composable D D')
    (composable E E') (isEqUpTo_tensorOneIso D D' E E')

end HomBicategory

end StatementNotions
