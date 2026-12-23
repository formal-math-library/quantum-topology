import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.InnerAnodyne
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.Classification.Pinned
import Canon.Other.Proofs.Lemmas.HigherCategory.EquivalenceEdge

/-!
# The quasicategory of vertices of a Segal space

Maps of simplicial sets into the vertices of the levels of a simplicial space are maps out of
discrete simplicial spaces. For a discretely fibrant Segal space these vertices form a
quasicategory, whose equivalences have exact inverses in the Segal space.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits HomotopicalAlgebra
open CartesianMonoidalCategory (fst snd lift)
open SSet.modelCategoryQuillen

universe u

namespace Canon.SimplicialSpace

variable {X : SimplicialSpace.{u}} {K L : SSet.{u}}

/-- Maps out of a discrete simplicial space are maps into the vertices of the levels. -/
@[simps]
def discreteHomEquiv (K : SSet.{u}) (X : SimplicialSpace.{u}) :
    (discreteSpace K ⟶ X) ≃ (K ⟶ X.levelVertices) where
  toFun φ :=
    { app := fun a ↦ ↾fun x ↦ (φ.app a).app (op ⦋0⦌) x
      naturality := fun a b g ↦ by
        ext x
        exact ConcreteCategory.congr_hom (NatTrans.congr_app (φ.naturality g) (op ⦋0⦌)) x }
  invFun ψ :=
    { app := fun a ↦
        { app := fun l ↦ ↾fun x ↦
            (X.obj a).map (SimplexCategory.const l.unop ⦋0⦌ 0).op (ψ.app a x)
          naturality := fun l l' h ↦ by
            ext x
            change (X.obj a).map (SimplexCategory.const l'.unop ⦋0⦌ 0).op (ψ.app a x) =
              (X.obj a).map h ((X.obj a).map (SimplexCategory.const l.unop ⦋0⦌ 0).op (ψ.app a x))
            rw [← Functor.map_comp_apply]
            rfl }
      naturality := fun a b g ↦ by
        ext l x
        change (X.obj b).map (SimplexCategory.const l.unop ⦋0⦌ 0).op (ψ.app b (K.map g x)) =
          (X.map g).app l ((X.obj a).map (SimplexCategory.const l.unop ⦋0⦌ 0).op (ψ.app a x))
        rw [NatTrans.naturality_apply (X.map g), NatTrans.naturality_apply ψ]
        rfl }
  left_inv φ := by
    ext a l x
    change (X.obj a).map (SimplexCategory.const l.unop ⦋0⦌ 0).op ((φ.app a).app (op ⦋0⦌) x) = _
    rw [← NatTrans.naturality_apply (φ.app a)]
    rfl
  right_inv ψ := by
    ext a x
    change (X.obj a).map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op (ψ.app a x) = _
    rw [Subsingleton.elim (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0) (𝟙 _)]
    exact ConcreteCategory.congr_hom ((X.obj a).map_id (op ⦋0⦌)) _

/-- The point of the space of maps out of a discrete simplicial space given by a map into the
vertices. -/
def mapPoint (u : K ⟶ X.levelVertices) : (mapSpace (discreteSpace K) X) _⦋0⦌ :=
  mapSpace.ofHom ((discreteHomEquiv K X).symm u)

/-- The points of the space of maps out of a discrete simplicial space are the maps into the
vertices. -/
theorem mapPoint_bijective : Function.Bijective (mapPoint (X := X) (K := K)) := by
  refine Function.Bijective.comp ⟨fun φ ψ h ↦ ?_, fun z ↦ ?_⟩ (Equiv.bijective _)
  · refine NatTrans.ext (funext fun a ↦ ?_)
    have h' := congrArg (fun z ↦ lift (𝟙 _) (SSet.stdSimplex.isTerminalObj₀.from _) ≫
      NatTrans.app z a) h
    simpa [mapSpace.ofHom] using h'
  · refine ⟨{ app := fun a ↦ lift (𝟙 _) (SSet.stdSimplex.isTerminalObj₀.from _) ≫ z.app a
              naturality := fun a b g ↦ ?_ }, NatTrans.ext (funext fun a ↦ ?_)⟩
    · rw [Category.assoc, ← z.naturality g, ← Category.assoc, ← Category.assoc]
      refine congrArg (· ≫ z.app b) (CartesianMonoidalCategory.hom_ext _ _ ?_
        (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _))
      simp
    · change fst _ _ ≫ lift (𝟙 _) (SSet.stdSimplex.isTerminalObj₀.from _) ≫ z.app a = z.app a
      refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ z.app a) ?_).trans
        (Category.id_comp _))
      exact CartesianMonoidalCategory.hom_ext _ _ (by simp)
        (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)

/-- Restriction of points is restriction of maps. -/
theorem precomp_mapPoint (c : K ⟶ L) (u : L ⟶ X.levelVertices) :
    (mapSpace.precomp (discreteSpaceMap c) X).app _ (mapPoint u) = mapPoint (c ≫ u) :=
  rfl

/-- The point of a map out of a simplex evaluates to the simplex. -/
theorem evalStd_app_mapPoint (a : SimplexCategory)
    (u : SSet.stdSimplex.{u}.obj a ⟶ X.levelVertices) :
    (evalStd a X).hom.app _ (mapPoint u) =
      (SSet.yonedaEquiv (X := X.levelVertices) u : X.levelVertices.obj (op a)) := by
  change (X.obj (op a)).map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op (u.app (op a) _) = _
  rw [Subsingleton.elim (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0) (𝟙 _)]
  exact ConcreteCategory.congr_hom ((X.obj (op a)).map_id (op ⦋0⦌)) _

/-- Maps into the vertices extend along a map restriction along which is a trivial fibration. -/
theorem exists_extension_of_restrictionEquivalences {c : K ⟶ L}
    (h : X.restrictionEquivalences c) (u : K ⟶ X.levelVertices) :
    ∃ v : L ⟶ X.levelVertices, c ≫ v = u := by
  have := h (⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι (inferInstanceAs (Mono _))
  have sq : CommSq (SSet.Subcomplex.isInitialBot.to (mapSpace (discreteSpace L) X))
      (⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι (mapSpace.precomp (discreteSpaceMap c) X)
      (SSet.yonedaEquiv.symm (mapPoint u)) := ⟨SSet.Subcomplex.isInitialBot.hom_ext _ _⟩
  obtain ⟨v, hv⟩ := mapPoint_bijective.2 (SSet.yonedaEquiv sq.lift)
  refine ⟨v, mapPoint_bijective.1 ?_⟩
  rw [← precomp_mapPoint, hv, ← SSet.yonedaEquiv_comp, sq.fac_right, Equiv.apply_symm_apply]

/-- The vertices of the levels of a discretely fibrant Segal space form a quasicategory. -/
theorem IsDiscretelyFibrant.quasicategory_levelVertices (hF : X.IsDiscretelyFibrant)
    (hX : X.IsSegalSpace) : SSet.Quasicategory X.levelVertices := by
  refine ⟨fun n i σ h₀ hn ↦ ?_⟩
  obtain ⟨τ, hτ⟩ := exists_extension_of_restrictionEquivalences
    (restrictionEquivalences_of_innerAnodyne hF hX (SSet.innerAnodyneExtensions.horn_ι h₀ hn)) σ
  exact ⟨τ, hτ.symm⟩

/-- An equivalence among the vertices has exact left and right inverses. -/
theorem hasInverses_of_isEquivalenceEdge (e : X.levelVertices _⦋1⦌)
    (he : SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (X := X.levelVertices) e)) :
    HasLeftInverse (X := X) (SSet.yonedaEquiv.symm e) ∧
      HasRightInverse (X := X) (SSet.yonedaEquiv.symm e) := by
  obtain ⟨I⟩ := he
  have key : ∀ {a b : SimplexCategory} (g : a ⟶ b) (s : (X.obj (op b)) _⦋0⦌),
      SSet.yonedaEquiv.symm s ≫ X.map g.op = SSet.yonedaEquiv.symm ((X.map g.op).app _ s) :=
    fun g s ↦ SSet.yonedaEquiv_symm_comp s (X.map g.op)
  refine ⟨⟨SSet.yonedaEquiv.symm I.homInvId.simplex,
      SSet.yonedaEquiv.symm (X.levelVertices.δ 1 e), ?_, ?_⟩,
    ⟨SSet.yonedaEquiv.symm I.invHomId.simplex,
      SSet.yonedaEquiv.symm (X.levelVertices.δ 0 e), ?_, ?_⟩⟩
  · exact (key _ _).trans (congrArg _ I.homInvId.d₂)
  · exact (key _ _).trans ((congrArg _ I.homInvId.d₁).trans (key (SimplexCategory.σ 0) _).symm)
  · exact (key _ _).trans (congrArg _ I.invHomId.d₀)
  · exact (key _ _).trans ((congrArg _ I.invHomId.d₁).trans (key (SimplexCategory.σ 0) _).symm)

end Canon.SimplicialSpace
