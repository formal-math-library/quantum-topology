import Canon.Bridge.Proofs.HigherCat.PointedMorita.Base.FibreDiagonal
import Canon.CobordismGeneral.Algebras.Proofs.NamedReflection

/-!
# Adjunctions with given edges in the underlying n-fold Segal space

When the pinned cells of degree one of an n-uple space have adjunctions with all edges in a given
set for the edges of the set, then so has the underlying n-fold Segal space.

## Main results

* `HigherCat.Bridge.exists_unitCounitCellOf_underlyingSegal`
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat.Bridge

open CobordismGeneral.Algebras

variable {n : ℕ}

/-- The pinned space forgets to the space through the step. -/
theorem pinnedRestrict_comp_restrictObjectsι
    (S : SimplicialObject (NUpleSimplicialSpace.{u} (n + 1))) :
    pinnedRestrict S ≫ (onePlaceEach n).map ((restrictObjectsι (n + 1)).app S) =
      pinnedι ((onePlaceEach n).obj S) := by
  refine NatTrans.ext (funext fun a => NatTrans.ext (funext fun b => ?_))
  have h : pinnedRestrictLevel S a b ≫ hoPullback.fst _ _ = hoPullback.fst _ _ :=
    (hoPullback.map_fst ..).trans (Category.comp_id _)
  exact (congrArg (pinnedRestrictLevel S a b ≫ ·)
    (restrictObjectsι_app_app_app S a ((onePlace n).op.obj b))).trans h

/-- Every edge of the pinned space that lies in the set `Q` is, up to paths, the edge `ij` of an
adjunction all of whose edges lie in `Q`. -/
def HasAdjunctionsIn (Y : SimplicialObject (SimplicialObject SSet.{u}))
    (Q : Set (SSet.π₀ ((Y _⦋1⦌) _⦋0⦌))) (i j : Fin 5) : Prop :=
  ∀ p : levelPoint (pinned Y) 1, SSet.π₀.mk (mapPoint (pinnedι Y) p) ∈ Q →
    ∃ ω η ε, UnitCounitCellOf (pinned Y) ω η ε ∧
      SSet.π₀.mk (edgeOf (pinned Y) ω i j) = SSet.π₀.mk p ∧
        ∀ θ : ⦋1⦌ ⟶ ⦋4⦌, SSet.π₀.mk (levelMap θ (mapPoint (pinnedι Y) ω)) ∈ Q

/-- Adjunctions with edges in a set in a pinned space move along a map and back along a levelwise
equivalence. -/
theorem exists_unitCounitCellOf_of_pinned {Y T R C : SimplicialObject (SimplicialObject SSet.{u})}
    (φ : Y ≅ T) {r : pinned T ⟶ R} {ι : R ⟶ T} (hr : r ≫ ι = pinnedι T) {Ψ : C ⟶ R} {c : C ⟶ Y}
    (hc : Ψ ≫ ι = c ≫ φ.hom) (kC : ∀ a b, SSet.KanComplex ((C.obj a).obj b))
    (kR : ∀ a b, SSet.KanComplex ((R.obj a).obj b))
    (hΨ : ∀ a b, IsWeakEquivalence ((Ψ.app a).app b)) {Q : Set (SSet.π₀ ((Y _⦋1⦌) _⦋0⦌))}
    {i j : Fin 5} (H : HasAdjunctionsIn Y Q i j)
    {g : levelPoint C 1} {p : levelPoint (pinned T) 1}
    (hp : SSet.π₀.mk (mapPoint r p) = SSet.π₀.mk (mapPoint Ψ g))
    (hg : SSet.π₀.mk (mapPoint c g) ∈ Q) :
    ∃ ω η ε, UnitCounitCellOf C ω η ε ∧ SSet.π₀.mk (edgeOf C ω i j) = SSet.π₀.mk g ∧
      ∀ θ : ⦋1⦌ ⟶ ⦋4⦌, SSet.π₀.mk (levelMap θ (mapPoint c ω)) ∈ Q := by
  let F : pinned Y ⟶ R := pinnedMap φ.hom ≫ r
  have eF : F ≫ ι ≫ φ.inv = pinnedι Y := by
    rw [Category.assoc, reassoc_of% hr, reassoc_of% pinnedMap_comp_pinnedι φ.hom, φ.hom_inv_id,
      Category.comp_id]
  have ec : Ψ ≫ ι ≫ φ.inv = c := by
    rw [reassoc_of% hc, φ.hom_inv_id, Category.comp_id]
  have key : ∀ {a : ℕ} (y : levelPoint (pinned Y) a) (z : levelPoint C a),
      SSet.π₀.mk (mapPoint F y) = SSet.π₀.mk (mapPoint Ψ z) →
        SSet.π₀.mk (mapPoint (pinnedι Y) y) = SSet.π₀.mk (mapPoint c z) := fun y z h => by
    rw [← eF, ← ec]
    exact π₀_mapPoint_eq (ι ≫ φ.inv) h
  have hF : SSet.π₀.mk (mapPoint F (mapPoint (pinnedMap φ.inv) p)) = SSet.π₀.mk (mapPoint Ψ g) := by
    have e : pinnedMap φ.inv ≫ F = r := by
      rw [← Category.assoc, pinnedMap_comp, φ.inv_hom_id, pinnedMap_id, Category.id_comp]
    exact (congrArg (fun f => SSet.π₀.mk (mapPoint f p)) e).trans hp
  obtain ⟨ω, η, ε, hω, hij, hθ⟩ := H _ ((congrArg (· ∈ Q) (key _ _ hF)).mpr hg)
  obtain ⟨ω', hω'⟩ : ∃ ω' : levelPoint C 4, SSet.π₀.mk (mapPoint F ω) =
      SSet.π₀.mk (mapPoint Ψ ω') := by
    obtain ⟨w, hw⟩ := (hΨ (op ⦋4⦌) (op ⦋0⦌)).bijective_mapπ₀.2 (SSet.π₀.mk (mapPoint F ω))
    obtain ⟨w, rfl⟩ := w.mk_surjective
    exact ⟨w, hw.symm⟩
  have rows : ∀ a, ReflectsArrows (Ψ.app a) := fun a =>
    .of_isWeakEquivalence (kC a) (kR a) (hΨ a)
  obtain ⟨η₁, ε₁, h₁, -, -⟩ := exists_unitCounitCellOf_of_π₀_eq kR hω' (hω.map F)
  obtain ⟨η₂, ε₂, h₂, -, -⟩ := exists_unitCounitCellOf_of_map Ψ (rows _) (rows _) h₁
  refine ⟨ω', η₂, ε₂, h₂, (hΨ (op ⦋1⦌) (op ⦋0⦌)).bijective_mapπ₀.1 ?_, fun θ => ?_⟩
  · rw [← π₀_mk_edgeOf_map]
    refine (IsMarked.π₀_levelMap_eq _ hω'.symm).trans ((π₀_mk_edgeOf_map F ω i j).trans ?_)
    rw [hij]
    exact hF
  · exact IsMarked.π₀_levelMap_eq θ (key _ _ hω') ▸ hθ θ

/-- **Adjunctions with edges in a set** pass from the pinned cells of degree one to the underlying
n-fold Segal space. -/
theorem exists_unitCounitCellOf_underlyingSegal (hn : 2 ≤ n) {X : NUpleSimplicialSpace.{u} n}
    (hX : ∀ k, SSet.KanComplex (X.obj k)) {Q : Set (SSet.π₀ (((X.cells 1) _⦋1⦌) _⦋0⦌))}
    {i j : Fin 5} (H : HasAdjunctionsIn (X.cells 1) Q i j)
    (g : levelPoint (((underlyingSegal n).obj X).cells 1) 1)
    (hg : SSet.π₀.mk (mapPoint (cellsMap 1 ((underlyingSegalCounit n).app X)) g) ∈ Q) :
    ∃ ω η ε, UnitCounitCellOf (((underlyingSegal n).obj X).cells 1) ω η ε ∧
      SSet.π₀.mk (edgeOf (((underlyingSegal n).obj X).cells 1) ω i j) = SSet.π₀.mk g ∧
        ∀ θ : ⦋1⦌ ⟶ ⦋4⦌, SSet.π₀.mk (levelMap θ (mapPoint
          (cellsMap 1 ((underlyingSegalCounit n).app X)) ω)) ∈ Q := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
  obtain ⟨Ψ, hΨ, eΨ⟩ := exists_cellsPlace_underlyingSegal X hX
  have kS : ∀ a k, SSet.KanComplex ((((splitFirst (n + 1)).obj X).obj a).obj k) := fun a κ =>
    hX (op ((consFunctor (n + 1)).obj (Opposite.unop a, Opposite.unop κ)))
  obtain ⟨p, -, hp⟩ := exists_pinnedRestrict_lift ((splitFirst (n + 1)).obj X) kS (mapPoint Ψ g) _
    rfl
  exact exists_unitCounitCellOf_of_pinned (cellsPlace X) (pinnedRestrict_comp_restrictObjectsι _) eΨ
    (fun _ _ => kanComplex_underlyingSegal_obj (n + 2) _ hX _)
    (fun a _ => kanComplex_restrictObjects_obj_obj _ kS a _) hΨ H hp hg

end HigherCat.Bridge
