import Canon.Other.Proofs.HigherCategory.SegalSpace.NFold
import Canon.Other.Proofs.HigherCategory.SimplicialSpace.HomotopyPullback

/-!
# The core of an n-uple simplicial space

An `n`-fold Segal space is an `n`-uple one whose levels with a vanishing index are degenerate in
the later indices. The core of an `n`-uple simplicial space is the union of the components of its
levels with this property. For a complete `n`-uple Segal space it is the underlying `n`-fold Segal
space.
-/

open CategoryTheory Simplicial Opposite

universe u

namespace Canon.MultiSimplicialSpace

variable {n : ℕ} (U : MultiSimplicialSpace.{u} n)

/-- The components of a level all whose restrictions to a shape with vanishing `i`-th index are
components of degeneracies from the shape with the indices above `i` set to `0`. -/
def coreComponents (k : MultiSimplex n) : Set (SSet.π₀ (U.obj (op k))) :=
  {c | ∀ (i : Fin n) (k' : MultiSimplex n) (θ : k' ⟶ k), k' i = ⦋0⦌ →
    SSet.mapπ₀ (U.map θ.op) c ∈ Set.range (SSet.mapπ₀ (U.map (toZeroAbove i k').op))}

/-- A map of diagrams and a restriction preserve these components. -/
lemma mapπ₀_mem_coreComponents {U' : MultiSimplicialSpace.{u} n} (φ : U ⟶ U')
    {k' k : MultiSimplex n} (θ : k' ⟶ k) {c : SSet.π₀ (U.obj (op k))}
    (hc : c ∈ U.coreComponents k) :
    SSet.mapπ₀ (U.map θ.op ≫ φ.app (op k')) c ∈ U'.coreComponents k' := by
  intro i k'' η hk
  obtain ⟨d, hd⟩ := hc i k'' (η ≫ θ) hk
  refine ⟨SSet.mapπ₀ (φ.app _) d, ?_⟩
  rw [← SSet.mapπ₀_comp_apply, ← φ.naturality, SSet.mapπ₀_comp_apply, hd,
    ← SSet.mapπ₀_comp_apply, ← SSet.mapπ₀_comp_apply, op_comp, U.map_comp,
    Category.assoc, Category.assoc, φ.naturality]

/-- The map induced on the unions of these components. -/
def coreLift {U' : MultiSimplicialSpace.{u} n} (φ : U ⟶ U') {k k' : (MultiSimplex n)ᵒᵖ}
    (f : k ⟶ k') : (componentsSubcomplex (U.obj k) (U.coreComponents k.unop) : SSet) ⟶
      (componentsSubcomplex (U'.obj k') (U'.coreComponents k'.unop) : SSet) :=
  SSet.Subcomplex.lift
    ((componentsSubcomplex (U.obj k) (U.coreComponents k.unop)).ι ≫ U.map f ≫ φ.app k') (by
      rintro l _ ⟨⟨x, hx⟩, rfl⟩ v
      have := U.mapπ₀_mem_coreComponents φ f.unop (hx v)
      rw [SSet.mapπ₀_mk] at this
      have e := NatTrans.naturality_apply (U.map f ≫ φ.app k')
        (SimplexCategory.const ⦋0⦌ l.unop v).op x
      exact (congrArg (fun y ↦ SSet.π₀.mk y ∈ U'.coreComponents k'.unop) e).mp this)

@[reassoc (attr := simp)]
lemma coreLift_ι {U' : MultiSimplicialSpace.{u} n} (φ : U ⟶ U') {k k' : (MultiSimplex n)ᵒᵖ}
    (f : k ⟶ k') :
    U.coreLift φ f ≫ (componentsSubcomplex (U'.obj k') (U'.coreComponents k'.unop)).ι =
      (componentsSubcomplex (U.obj k) (U.coreComponents k.unop)).ι ≫ U.map f ≫ φ.app k' :=
  rfl

/-- The core: at each multi-index the union of the components which are essentially constant
above every vanishing index. -/
def core : MultiSimplicialSpace.{u} n where
  obj k := (componentsSubcomplex (U.obj k) (U.coreComponents k.unop) : SSet)
  map f := U.coreLift (𝟙 U) f
  map_id k := by
    rw [← cancel_mono (componentsSubcomplex (U.obj k) (U.coreComponents k.unop)).ι]
    simp
  map_comp {k k' k''} f g := by
    rw [← cancel_mono (componentsSubcomplex (U.obj k'') (U.coreComponents k''.unop)).ι]
    simp

/-- The inclusion of the core. -/
def coreι : U.core ⟶ U where
  app k := (componentsSubcomplex (U.obj k) (U.coreComponents k.unop)).ι
  naturality _ _ f := by simp [core]

instance : Mono U.coreι :=
  have : ∀ k, Mono (U.coreι.app k) := fun k ↦
    inferInstanceAs (Mono (componentsSubcomplex (U.obj k) (U.coreComponents k.unop)).ι)
  NatTrans.mono_of_mono_app _

variable {U}

/-- The map of cores induced by a map of diagrams. -/
def coreMap {U' : MultiSimplicialSpace.{u} n} (φ : U ⟶ U') : U.core ⟶ U'.core where
  app k := U.coreLift φ (𝟙 k)
  naturality k k' f := by
    refine (cancel_mono (componentsSubcomplex (U'.obj k') (U'.coreComponents k'.unop)).ι).1 ?_
    change (U.coreLift (𝟙 U) f ≫ U.coreLift φ (𝟙 k')) ≫ _ =
      (U.coreLift φ (𝟙 k) ≫ U'.coreLift (𝟙 U') f) ≫ _
    simp [φ.naturality]

@[reassoc (attr := simp)]
lemma coreMap_ι {U' : MultiSimplicialSpace.{u} n} (φ : U ⟶ U') :
    coreMap φ ≫ U'.coreι = U.coreι ≫ φ :=
  NatTrans.ext (funext fun k ↦ by
    change U.coreLift φ (𝟙 k) ≫ _ = _
    simp [coreι]
    rfl)

end Canon.MultiSimplicialSpace
