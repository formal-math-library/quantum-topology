/-
Simplices of families of singular manifolds with a marked member.
-/
import Canon.Lemmas.InfinityCat.CoherentRetract
import Canon.Lemmas.Topology.Conical.FamilyFibre

/-!
# Marking a member in a simplex of families

A simplex of families with a marked member is a simplex of families with a member at every
vertex, carried to each other by the index maps.  These index maps only depend on the two
vertices, and compose.

## Main definitions and results

* `Topology.SnglrFam.indexBetween σ a b`: the index map between two vertices.
* `Topology.SnglrFamPt.mark σ c`: the simplex marked at the members `c`, and
  `Topology.SnglrFamPt.eq_of_forget_eq`: it is determined by the members.
-/

open CategoryTheory MonoidalCategory Opposite Simplicial SimplicialCategory SSet InfinityCat CoherentNerve

noncomputable section

namespace Topology

namespace SnglrFam

variable {J : Type} [LinearOrder J]
  (σ : EnrichedFunctor SSet.{0} (SimplicialThickening J) SnglrFam)

/-- The index map between two vertices. -/
def indexBetween (a b : J) (h : a ≤ b) : Fin (σ.obj ⟨a⟩).card → Option (Fin (σ.obj ⟨b⟩).card) :=
  HomSimplex.index ((σ.map ⟨a⟩ ⟨b⟩).app _ (Chains.edge a b h (op ⦋0⦌)))

/-- Every value between two vertices has their index map. -/
theorem index_app_eq_indexBetween {a b : J} (h : a ≤ b) (d : SimplexCategoryᵒᵖ)
    (v : (Chains a b).obj d) :
    HomSimplex.index ((σ.map ⟨a⟩ ⟨b⟩).app d v) = indexBetween σ a b h :=
  (index_app_eq_orderFunctor_map h d v).trans (index_app_eq_orderFunctor_map h _ _).symm

theorem indexBetween_self (a : J) (h : a ≤ a) (i : Fin (σ.obj ⟨a⟩).card) :
    indexBetween σ a a h i = some i := by
  rw [← index_app_eq_indexBetween σ h (op ⦋0⦌) (Chains.id a _), map_app_id]
  rfl

theorem indexBetween_trans {a b c : J} (hab : a ≤ b) (hbc : b ≤ c)
    (i : Fin (σ.obj ⟨a⟩).card) :
    indexBetween σ a c (hab.trans hbc) i =
      (indexBetween σ a b hab i).bind (indexBetween σ b c hbc) := by
  rw [← index_app_eq_indexBetween σ (hab.trans hbc) (op ⦋0⦌)
    (Chains.comp (Chains.edge a b hab _) (Chains.edge b c hbc _)), map_app_comp]
  rfl

/-- A restriction has the restricted index maps. -/
theorem indexBetween_comap {K : Type} [LinearOrder K] (f : K →o J) {a b : K} (h : a ≤ b) :
    indexBetween ((SimplicialThickening.functor f).comp SSet σ) a b h =
      indexBetween σ (f a) (f b) (f.monotone h) :=
  index_app_eq_indexBetween σ (f.monotone h) _ (Chains.push f (Chains.edge a b h _))

end SnglrFam

namespace SnglrFamPt

variable {J : Type} [LinearOrder J]
  {σ σ' : EnrichedFunctor SSet.{0} (SimplicialThickening J) SnglrFam}

/-- The members `c` are carried to each other by the index maps. -/
def IsCompatible (σ : EnrichedFunctor SSet.{0} (SimplicialThickening J) SnglrFam)
    (c : ∀ a, Fin (σ.obj ⟨a⟩).card) : Prop :=
  ∀ (a b : J) (h : a ≤ b), SnglrFam.indexBetween σ a b h (c a) = some (c b)

/-- The simplex marked at compatible members. -/
def mark (c : ∀ a, Fin (σ.obj ⟨a⟩).card) (hc : IsCompatible σ c) :
    EnrichedFunctor SSet.{0} (SimplicialThickening J) SnglrFamPt where
  obj a := ⟨σ.obj a, c a.as⟩
  map a b :=
    { app := fun d => ↾fun v => ⟨(σ.map a b).app d v, by
        rw [SnglrFam.index_app_eq_indexBetween σ
          (SimplicialThickening.Path.le ((v : ComposableArrows _ _).obj 0)) d v]
        exact hc _ _ _⟩
      naturality := fun d d' θ => by
        refine ConcreteCategory.hom_ext _ _ fun v => Subtype.ext ?_
        exact NatTrans.naturality_apply (σ.map a b) θ v }
  map_id a := by
    ext d x : 4
    refine Subtype.ext ?_
    exact congrArg (fun φ : 𝟙_ SSet.{0} ⟶ sHom (σ.obj a) (σ.obj a) => φ.app d x) (σ.map_id a)
  map_comp a b c' := by
    ext d x : 4
    refine Subtype.ext ?_
    exact congrArg (fun φ : (MonoidalCategoryStruct.tensorObj (sHom a b) (sHom b c') : SSet.{0}) ⟶
      sHom (σ.obj a) (σ.obj c') => φ.app d x) (σ.map_comp a b c')

/-- Marking does not change the families. -/
theorem mark_forget (c : ∀ a, Fin (σ.obj ⟨a⟩).card) (hc : IsCompatible σ c) :
    (mark c hc).comp SSet SnglrFamPt.forget = σ :=
  rfl

/-- The marked members of a simplex are compatible. -/
theorem isCompatible_idx (μ : EnrichedFunctor SSet.{0} (SimplicialThickening J) SnglrFamPt) :
    IsCompatible (μ.comp SSet SnglrFamPt.forget) fun a => (μ.obj ⟨a⟩).idx :=
  fun a b h => ((μ.map ⟨a⟩ ⟨b⟩).app _ (Chains.edge a b h (op ⦋0⦌))).2

/-- A marked simplex is determined by its families and the marked members. -/
theorem eq_of_forget_eq {μ μ' : EnrichedFunctor SSet.{0} (SimplicialThickening J) SnglrFamPt}
    (h : μ.comp SSet SnglrFamPt.forget = μ'.comp SSet SnglrFamPt.forget)
    (hidx : ∀ a, (μ.obj ⟨a⟩).idx.1 = (μ'.obj ⟨a⟩).idx.1) : μ = μ' := by
  have e : ∀ ν : EnrichedFunctor SSet.{0} (SimplicialThickening J) SnglrFamPt,
      ν = mark (σ := ν.comp SSet SnglrFamPt.forget) (fun a => (ν.obj ⟨a⟩).idx)
        (isCompatible_idx ν) := fun _ => rfl
  rw [e μ, e μ']
  have key : ∀ (ρ ρ' : EnrichedFunctor SSet.{0} (SimplicialThickening J) SnglrFam)
      (c : ∀ a, Fin (ρ.obj ⟨a⟩).card) (c' : ∀ a, Fin (ρ'.obj ⟨a⟩).card)
      (hc : IsCompatible ρ c) (hc' : IsCompatible ρ' c'),
      ρ = ρ' → (∀ a, (c a).1 = (c' a).1) → mark c hc = mark c' hc' := by
    rintro ρ _ c c' hc hc' rfl he
    obtain rfl : c = c' := funext fun a => Fin.ext (he a)
    rfl
  exact key _ _ _ _ _ _ h hidx

end SnglrFamPt

end Topology
