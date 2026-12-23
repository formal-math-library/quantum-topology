import Canon.Other.Proofs.HigherCategory.Bordism.Realisation
import Canon.Other.Proofs.HigherCategory.SegalSpace.Completion
import Canon.Other.Proofs.HigherCategory.SegalSpace.HomotopyFunctor
import Canon.Other.Proofs.HigherCategory.SegalSpace.ImageEdge
import Canon.Other.Proofs.HigherCategory.SegalSpace.SymmetricMonoidalLoops
import Canon.Other.Proofs.TQFT.UnorientedBordismCategory

/-!
# Comparison functors from bordisms of closed manifolds

When a symmetric monoidal functor from `nCob` into `h₁` of bordisms in one direction is the
identity on manifolds and bordisms, and when one from there into `h₁` of loops of bordisms in all
directions regards manifolds and bordisms as higher morphisms; both respect disjoint unions through
the comparison of a pair at `⟨2⟩` with its fold. The compatibility with loops makes sense for any
maps out of the two kinds of bordisms; both comparisons ask them to be completions.

## Main definitions

* `Canon.Bordism.IsBordismComparison`, `Canon.Bordism.IsLoopingComparison`.
-/

open CategoryTheory Simplicial Opposite MonoidalCategory

namespace Canon

-- tensor products are those of the monoidal category, rather than of its bare operations
attribute [local instance high] MonoidalCategory.toMonoidalCategoryStruct

namespace GammaSpace

variable {A B : GammaSpace.{0} 1} {hB : B.IsSymmetricMonoidalNFoldSegalSpace}

/-- In `h₁` the images of the two parts of a point at `⟨2⟩` tensor to the image of its fold: the
point, mapped into `B`, is a lift of the pair, and the tensor product is the fold of a lift. -/
noncomputable def imageSumIso (f : A ⟶ B)
    (v : ((A.segalSpaces.obj (SegalGamma.mk 2)) _⦋0⦌) _⦋0⦌) :
    let F := (segalSpacesMap f).app (SegalGamma.mk 1)
    let part : (SegalGamma.mk 2 ⟶ SegalGamma.mk 1) → B.HomotopyCategory hB := fun a ↦
      ⟨(F.app (op ⦋0⦌)).app (op ⦋0⦌) (((A.segalSpaces.map a).app (op ⦋0⦌)).app (op ⦋0⦌) v)⟩
    part (SegalGamma.proj 2 0) ⊗ part (SegalGamma.proj 2 1) ≅ part (SegalGamma.sumMap 2) :=
  let W : (B.homotopyGammaCategory hB).Level 2 :=
    ⟨(((segalSpacesMap f).app (SegalGamma.mk 2)).app (op ⦋0⦌)).app (op ⦋0⦌) v⟩
  have h : ∀ a : SegalGamma.mk 2 ⟶ SegalGamma.mk 1,
      (⟨(((segalSpacesMap f).app (SegalGamma.mk 1)).app (op ⦋0⦌)).app (op ⦋0⦌)
          (((A.segalSpaces.map a).app (op ⦋0⦌)).app (op ⦋0⦌) v)⟩ : B.HomotopyCategory hB) =
        ((B.homotopyGammaCategory hB).pr a).obj W := fun a ↦
    congrArg SimplicialSpace.HomotopyCategory.mk (ConcreteCategory.congr_hom (NatTrans.congr_app
      (NatTrans.congr_app ((segalSpacesMap f).naturality a) (op ⦋0⦌)) (op ⦋0⦌)) v)
  MonoidalCategory.tensorIso (eqToIso (h _)) (eqToIso (h _)) ≪≫
    GammaCategory.sumIso SegalGamma.isSum_two W ≪≫ eqToIso (h _).symm

end GammaSpace

namespace Bordism

open GammaSpace

variable {d : ℕ} {B₁ : GammaSpace.{0} 1} (η₁ : PBordOfDim (d + 1) 1 ⟶ B₁)
  {h₁ : B₁.IsSymmetricMonoidalNFoldSegalSpace}

/-- `G` is the identity on manifolds and bordisms along a map `η₁` out of bordisms in one direction:
it takes a manifold to the image of each thickening of it and, compatibly, the class of a bordism to
that of each element, thickened at both ends, of which it is the part between the third points; the
symmetric monoidal structure given with `G` sends disjointly thickened manifolds to their union. -/
def IsBordismCompatible (G : UnorientedBord d ⥤ B₁.HomotopyCategory h₁) [G.Braided] : Prop :=
  let P := (PBordOfDim (d + 1) 1).segalSpaces.obj (SegalGamma.mk 1)
  let F := (segalSpacesMap η₁).app (SegalGamma.mk 1)
  let P₂ := (PBordOfDim (d + 1) 1).segalSpaces
  ∃ φ : ∀ (M : UnorientedBord d) (v : (P _⦋0⦌) _⦋0⦌)
      (a : M.manifold.carrier → ℕ → ℝ),
      IsThickening v M.manifold a → (G.obj M ≅ ⟨(F.app (op ⦋0⦌)).app (op ⦋0⦌) v⟩),
    (∀ (M N : UnorientedBord d) (W : UnorientedBordism M.manifold N.manifold)
      (v : (P _⦋1⦌) _⦋0⦌) (a₀ : M.manifold.carrier → ℕ → ℝ) (a₁ : N.manifold.carrier → ℕ → ℝ)
      (t₀ : IsThickening ((P.vertexMap ⦋1⦌ 0).app (op ⦋0⦌) v) M.manifold a₀)
      (t₁ : IsThickening ((P.vertexMap ⦋1⦌ 1).app (op ⦋0⦌) v) N.manifold a₁),
      IsEmbeddedBordism v W a₀ a₁ →
        G.map (UnorientedBord.homMk W) ≫ (φ N _ a₁ t₁).hom = (φ M _ a₀ t₀).hom ≫
          SimplicialSpace.HomotopyCategory.imageEdge
            (h₁.isSegalSpace_segalSpaces (SegalGamma.mk 1)) F v) ∧
    ∀ (M N : UnorientedBord d) (v : ((P₂.obj (SegalGamma.mk 2)) _⦋0⦌) _⦋0⦌)
      (a : M.manifold.carrier → ℕ → ℝ) (b : N.manifold.carrier → ℕ → ℝ)
      (t₀ : IsThickening (((P₂.map (SegalGamma.proj 2 0)).app (op ⦋0⦌)).app (op ⦋0⦌) v)
        M.manifold a)
      (t₁ : IsThickening (((P₂.map (SegalGamma.proj 2 1)).app (op ⦋0⦌)).app (op ⦋0⦌) v)
        N.manifold b)
      (t : IsThickening (((P₂.map (SegalGamma.sumMap 2)).app (op ⦋0⦌)).app (op ⦋0⦌) v)
        (M ⊗ N).manifold (Sum.elim a b)),
      Functor.LaxMonoidal.μ G M N ≫ (φ (M ⊗ N) _ (Sum.elim a b) t).hom =
        ((φ M _ a t₀).hom ⊗ₘ (φ N _ b t₁).hom) ≫ (imageSumIso (hB := h₁) η₁ v).hom

/-- The first map of Remark 10.2, the equivalence `nCob ≅ h₁(Bord_n^{(∞,1)})` of Proposition 8.20:
`η₁` is the completion of bordisms in one direction, as `Bord_n^{(∞,1)}` is, and `G`, out of `nCob`
as it is composed there, is inverse to the functor of Section 8: it takes manifolds, bordisms and
disjoint unions to the classes of elements thickening, embedding and uniting them.


-/
def IsBordismComparison (G : UnorientedBord d ⥤ B₁.HomotopyCategory h₁) [G.Braided] : Prop :=
  GammaSpace.IsCompletion η₁ ∧ IsBordismCompatible η₁ G

variable {B : GammaSpace.{0} (d + 1)} (η : PBord (d + 1) ⟶ B)
  (e : ((PBord (d + 1)).obj (SegalGamma.mk 0, op fun _ ↦ ⦋0⦌)) _⦋0⦌)
  {hB : (symmetricMonoidalLoops (k := d) (n := 1) B
    ((η.app (SegalGamma.mk 0, op fun _ ↦ ⦋0⦌)).app (op ⦋0⦌) e)).IsSymmetricMonoidalNFoldSegalSpace}

/-- `K` regards manifolds and bordisms as higher morphisms between iterated empty manifolds: along
maps `η₁` and `η` out of bordisms in one and in all directions, it takes the image of an element in
one direction to each loop to which an element looping to it under the map `u` of Theorem 7.4 is
moved, compatibly for objects and morphisms, and the symmetric monoidal structure given with it
does so to disjoint pairs. The path to the loop, in the fibrant replacement, is compared too. -/
def IsLoopingCompatible (K : B₁.HomotopyCategory h₁ ⥤
    (symmetricMonoidalLoops (k := d) (n := 1) B
      ((η.app (SegalGamma.mk 0, op fun _ ↦ ⦋0⦌)).app (op ⦋0⦌) e)).HomotopyCategory hB) [K.Braided] :
    Prop :=
  let P := (PBordOfDim (d + 1) 1).segalSpaces.obj (SegalGamma.mk 1)
  let F := (segalSpacesMap η₁).app (SegalGamma.mk 1)
  let L := (symmetricMonoidalLoops (k := d) (n := 1) B
    ((η.app (SegalGamma.mk 0, op fun _ ↦ ⦋0⦌)).app (op ⦋0⦌) e)).segalSpaces.obj (SegalGamma.mk 1)
  let Q := MultiSimplicialSpace.direction
    (((PBord (d + 1)).level 1).innerPart fun _ : Fin d ↦ ⦋1⦌) (0 : Fin 1) fun _ ↦ ⦋0⦌
  let R := MultiSimplicialSpace.direction
    ((GammaSpace.level (InjectiveReplacement.obj B) 1).innerPart fun _ : Fin d ↦ ⦋1⦌)
      (0 : Fin 1) fun _ ↦ ⦋0⦌
  let η' := η ≫ InjectiveReplacement.unit B
  let P₂ := (PBordOfDim (d + 1) 1).segalSpaces
  let Λ := symmetricMonoidalLoops (k := d) (n := 1) B
    ((η.app (SegalGamma.mk 0, op fun _ ↦ ⦋0⦌)).app (op ⦋0⦌) e)
  let b := op ((MultiSimplex.innerIncl fun _ : Fin d ↦ ⦋1⦌).obj
    ((Functor.pi' fun i : Fin 1 ↦ if i = 0 then 𝟭 SimplexCategory
      else (Functor.const SimplexCategory).obj ⦋0⦌).obj ⦋0⦌))
  let Qf := fun (f : SegalGamma.mk 2 ⟶ SegalGamma.mk 1) ↦
    (((PBord (d + 1)).levels.map f).app b).app (op ⦋0⦌)
  let Rf := fun (f : SegalGamma.mk 2 ⟶ SegalGamma.mk 1) ↦
    (((GammaSpace.levels (InjectiveReplacement.obj B)).map f).app b).app (op ⦋1⦌)
  let Pf := fun (f : SegalGamma.mk 2 ⟶ SegalGamma.mk 1) ↦
    ((P₂.map f).app (op ⦋0⦌)).app (op ⦋0⦌)
  let Lf := fun (f : SegalGamma.mk 2 ⟶ SegalGamma.mk 1) ↦
    ((Λ.segalSpaces.map f).app (op ⦋0⦌)).app (op ⦋0⦌)
  ∃ θ : ∀ (v : (P _⦋0⦌) _⦋0⦌) (w : (Q _⦋0⦌) _⦋0⦌) (σ : (L _⦋0⦌) _⦋0⦌)
      (H : (R _⦋0⦌) _⦋1⦌),
      IsLoopingOf v (BordismFamily.toOfDim w) → IsLoopAlong (k := d) (n := 1) η' e w σ H →
        (K.obj ⟨(F.app (op ⦋0⦌)).app (op ⦋0⦌) v⟩ ≅ ⟨σ⟩),
    (∀ (v : (P _⦋1⦌) _⦋0⦌) (w : (Q _⦋1⦌) _⦋0⦌) (σ : (L _⦋1⦌) _⦋0⦌) (H : (R _⦋1⦌) _⦋1⦌)
      (l₀ : IsLoopingOf ((P.vertexMap ⦋1⦌ 0).app (op ⦋0⦌) v)
        (BordismFamily.toOfDim ((Q.vertexMap ⦋1⦌ 0).app (op ⦋0⦌) w)))
      (l₁ : IsLoopingOf ((P.vertexMap ⦋1⦌ 1).app (op ⦋0⦌) v)
        (BordismFamily.toOfDim ((Q.vertexMap ⦋1⦌ 1).app (op ⦋0⦌) w)))
      (s₀ : IsLoopAlong (k := d) (n := 1) η' e ((Q.vertexMap ⦋1⦌ 0).app (op ⦋0⦌) w)
        ((L.vertexMap ⦋1⦌ 0).app (op ⦋0⦌) σ) ((R.vertexMap ⦋1⦌ 0).app (op ⦋1⦌) H))
      (s₁ : IsLoopAlong (k := d) (n := 1) η' e ((Q.vertexMap ⦋1⦌ 1).app (op ⦋0⦌) w)
        ((L.vertexMap ⦋1⦌ 1).app (op ⦋0⦌) σ) ((R.vertexMap ⦋1⦌ 1).app (op ⦋1⦌) H)),
      IsLoopingOf v (BordismFamily.toOfDim w) → IsLoopAlong (k := d) (n := 1) η' e w σ H →
        K.map (SimplicialSpace.HomotopyCategory.imageEdge
            (h₁.isSegalSpace_segalSpaces (SegalGamma.mk 1)) F v) ≫ (θ _ _ _ _ l₁ s₁).hom =
          (θ _ _ _ _ l₀ s₀).hom ≫ SimplicialSpace.HomotopyCategory.imageEdge
            (hB.isSegalSpace_segalSpaces (SegalGamma.mk 1)) (𝟙 L) σ) ∧
    let p₀ := SegalGamma.proj 2 0
    let p₁ := SegalGamma.proj 2 1
    let p := SegalGamma.sumMap 2
    ∀ (v : ((P₂.obj (SegalGamma.mk 2)) _⦋0⦌) _⦋0⦌)
      (w : ((PBord (d + 1)).obj (SegalGamma.mk 2, b)) _⦋0⦌)
      (σ : ((Λ.segalSpaces.obj (SegalGamma.mk 2)) _⦋0⦌) _⦋0⦌)
      (H : ((InjectiveReplacement.obj B).obj (SegalGamma.mk 2, b)) _⦋1⦌)
      (l₀ : IsLoopingOf (Pf p₀ v) (BordismFamily.toOfDim (Qf p₀ w)))
      (s₀ : IsLoopAlong (k := d) (n := 1) η' e (Qf p₀ w) (Lf p₀ σ) (Rf p₀ H))
      (l₁ : IsLoopingOf (Pf p₁ v) (BordismFamily.toOfDim (Qf p₁ w)))
      (s₁ : IsLoopAlong (k := d) (n := 1) η' e (Qf p₁ w) (Lf p₁ σ) (Rf p₁ H))
      (l : IsLoopingOf (Pf p v) (BordismFamily.toOfDim (Qf p w)))
      (s : IsLoopAlong (k := d) (n := 1) η' e (Qf p w) (Lf p σ) (Rf p H)),
      IsLoopingOf v (BordismFamily.toOfDim w) → IsLoopAlong (k := d) (n := 1) η' e w σ H →
      Functor.LaxMonoidal.μ K _ _ ≫ K.map (imageSumIso (hB := h₁) η₁ v).hom ≫
          (θ _ _ _ _ l s).hom =
        ((θ _ _ _ _ l₀ s₀).hom ⊗ₘ (θ _ _ _ _ l₁ s₁).hom) ≫
          (imageSumIso (hB := hB) (𝟙 Λ) σ).hom

/-- The second arrow of the map `nCob ≅ h₁(Bord_n^{(∞,1)}) → h₁(Ω^{n-1} Bord_n)` of Remark 10.2:
`h₁` of the morphism of symmetric monoidal `(∞,1)`-categories of Corollary 7.7. Here `η₁` and `η`
are completions of the bordisms in one and in all directions, as `Bord_n^{(∞,1)}` and `Bord_n` are,
and `K` regards manifolds and bordisms as higher morphisms between iterated empty manifolds, by the
map `u` of Theorem 7.4.


-/
def IsLoopingComparison (K : B₁.HomotopyCategory h₁ ⥤
    (symmetricMonoidalLoops (k := d) (n := 1) B
      ((η.app (SegalGamma.mk 0, op fun _ ↦ ⦋0⦌)).app (op ⦋0⦌) e)).HomotopyCategory hB) [K.Braided] :
    Prop :=
  GammaSpace.IsCompletion η₁ ∧ GammaSpace.IsCompletion η ∧ IsLoopingCompatible η₁ η e K

end Bordism

end Canon
