import Canon.InfinityCat.LinearFunctors
import Canon.Lemmas.InfinityCat.CodiscreteNerveProduct
import Canon.Lemmas.InfinityCat.CoreKanComplex
import Canon.Lemmas.InfinityCat.EquivalentOver
import Canon.Lemmas.InfinityCat.NerveFibration
import Canon.Lemmas.SatakeTheory.Tori.Lift.Fibration

/-!
# Values of the sections over one object

Let `π : D ⥤ O` be a fibred category and `q` a coCartesian fibration over `N(D)`.  The sections of
`q` along `π` over an object of `O` have a value at each object of `D` above it, and these values
are jointly conservative.

See more: Lurie, *Higher topos theory*, Corollary 3.2.2.13 and Proposition 5.1.2.1.

## Main definitions and results

* `SatakeTheory.SectionFamily.fibreEval`, `SatakeTheory.SectionFamily.fibreValue`: the values.
* `SatakeTheory.SectionFamily.isInvertibleEdge_of_fibreValue`: an arrow of sections with invertible
  values is invertible.
* `SatakeTheory.SectionFamily.fibreMap_lift_fibreValue`: the values of the sections given by a map.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat

namespace SatakeTheory.SectionFamily

variable {S T E : SSet.{u}} (t : T ⟶ S) (p : E ⟶ T) (s : S _⦋0⦌)

/-- The values of the sections over a vertex at the simplices above it. -/
noncomputable def fibreEval : (fibre (proj t p) s : SSet.{u}) ⊗ (fibre t s : SSet.{u}) ⟶ E :=
  valueMap (fst _ _ ≫ (fibre (proj t p) s).ι) (snd _ _ ≫ (fibre t s).ι) (by
    simp only [Category.assoc, fibre_ι_comp, comp_const])

variable {t p s}

/-- The values lie over their arguments. -/
theorem fibreEval_comp : fibreEval t p s ≫ p = snd _ _ ≫ (fibre t s).ι :=
  valueMap_comp _ _ _

/-- The value of the sections over a vertex at a vertex above it. -/
noncomputable def fibreValue (a : (fibre t s : SSet.{u}) _⦋0⦌) :
    (fibre (proj t p) s : SSet.{u}) ⟶ fibre p ((fibre t s).ι.app _ a) :=
  Subcomplex.lift (CartesianMonoidalCategory.lift (𝟙 _) (SSet.const a) ≫ fibreEval t p s)
    (range_le_fibre p _ _ (by rw [Category.assoc, fibreEval_comp, lift_snd_assoc, const_comp]))

/-- The value of an arrow of sections at an invertible edge is coCartesian if the value at the
source of the edge is invertible. -/
theorem isCoCartesianEdge_fibreEval [Quasicategory T] (hp : InnerFibration p)
    {x y : (fibre (proj t p) s : SSet.{u}) _⦋0⦌} (e : Edge x y)
    {a b : (fibre t s : SSet.{u}) _⦋0⦌} (f : Edge a b) (hf : IsInvertibleEdge f)
    (he : IsInvertibleEdge (e.map (fibreValue a))) :
    IsCoCartesianEdge p ((fibreEval t p s).app _ (e.edge, f.edge)) := by
  have := quasicategory_of_innerFibration p
  let F : SSet.{u} := fibre (proj t p) s
  let K : SSet.{u} := fibre t s
  let z : (F ⊗ K : SSet.{u}) _⦋2⦌ := (F.σ 1 e.edge, K.σ 0 f.edge)
  have h₀ : (F ⊗ K : SSet.{u}).δ 0 z =
      ((SSet.const y : K ⟶ F).app _ f.edge, f.edge) := by
    refine Prod.ext ?_ (δ_comp_σ_self_apply (S := K) 0 f.edge)
    exact ((δ_comp_σ_of_le_apply (S := F) (i := 0) (j := 0) le_rfl e.edge).trans
      (congrArg (F.σ 0) e.tgt_eq)).trans
        (congrArg (fun θ : ⦋1⦌ ⟶ ⦋0⦌ => F.map θ.op y) (Subsingleton.elim _ _))
  have h₁ : (F ⊗ K : SSet.{u}).δ 1 z = (e.edge, f.edge) :=
    Prod.ext (δ_comp_σ_self_apply (S := F) 1 e.edge) (δ_comp_σ_succ_apply (S := K) 0 f.edge)
  have h₂ : (F ⊗ K : SSet.{u}).δ 2 z =
      (e.edge, (SSet.const a : F ⟶ K).app _ e.edge) := by
    refine Prod.ext (δ_comp_σ_succ_apply (S := F) 1 e.edge) ?_
    exact ((δ_comp_σ_of_gt_apply (S := K) (i := 1) (j := 0) (by decide) f.edge).trans
      (congrArg (K.σ 0) f.src_eq)).trans
        (congrArg (fun θ : ⦋1⦌ ⟶ ⦋0⦌ => K.map θ.op a) (Subsingleton.elim _ _))
  have hi : ∀ {X : SSet.{u}} {a b : X _⦋0⦌} {f : Edge a b} (φ : X ⟶ E), IsInvertibleEdge f →
      IsCoCartesianEdge p (φ.app _ f.edge) := fun {X a b f} φ hf => by
    obtain ⟨I⟩ := (hf.map φ).nonempty_invStruct
    exact isCoCartesianEdge_of_isInvertibleEdge hp (f.map φ) ⟨I.ofEq rfl⟩
  rw [← h₁, δ_naturality_apply]
  refine IsCoCartesianEdge.long_of_triangle hp _ ?_ ?_
  · rw [← δ_naturality_apply, h₂]
    exact hi (fibre p _).ι he
  · rw [← δ_naturality_apply, h₀]
    exact hi (CartesianMonoidalCategory.lift (SSet.const y) (𝟙 _) ≫ fibreEval t p s) hf

variable {O D : Type u} [Category.{0} O] [Category.{0} D] {π : D ⥤ O} {q : E ⟶ nerve D}

/-- **The values of sections are jointly conservative.** -/
theorem isInvertibleEdge_of_fibreValue [π.IsFibered] (hq : IsCoCartesianFibration q)
    {s : (nerve O) _⦋0⦌} {x y : (fibre (proj (nerveMap π) q) s : SSet.{u}) _⦋0⦌} (e : Edge x y)
    (he : ∀ a : (fibre (nerveMap π) s : SSet.{u}) _⦋0⦌, IsInvertibleEdge (e.map (fibreValue a))) :
    IsInvertibleEdge e := by
  have := hq.1
  have := innerFibration_proj (π := π) hq.1
  have := innerFibration_nerveMap π
  refine CoreKan.isInvertibleEdge_of_invStruct (IsCoCartesianEdge.invStruct_fibre e
    (IsTransport.isCoCartesianEdge hq fun {c d} f h hf => ?_)).some
  have hs : (nerveMap π).app _ (nerve.edgeMk f).edge = (nerve O).σ 0 s :=
    (h.trans (congrArg (fun φ => φ.app (op ⦋1⦌) e.edge) (fibre_ι_comp _ s))).trans
      (congrArg (fun θ : ⦋1⦌ ⟶ ⦋0⦌ => (nerve O).map θ.op s) (Subsingleton.elim _ _))
  have : IsIso (π.map f) := by
    have h : ∀ c : ComposableArrows O 1, c = (nerve O).σ 0 s → IsIso (c.map' 0 1) := by
      obtain ⟨z, rfl⟩ := nerveEquiv.symm.surjective s
      rintro _ rfl
      exact inferInstanceAs (IsIso (𝟙 z))
    exact h _ hs
  have := Functor.IsStronglyCartesian.isIso_of_base_isIso π (π.map f) f
  obtain ⟨a, ha, hai⟩ := exists_invertible_fibre_edge (q := nerveMap π) (f := nerve.edgeMk f)
    (CoreKan.isInvertibleEdge_of_invStruct ((isInvertibleEdge_nerve_mk₁ f).some.ofEq rfl)) hs
  refine (congrArg (IsCoCartesianEdge q) ?_).mp
    (isCoCartesianEdge_fibreEval hq.1 e (Edge.mk' a) hai (he _))
  exact eval_congr rfl ha ((congrArg _ ha).trans h) h

section Lift

variable {S T E K : SSet.{u}} {t : T ⟶ S} {p : E ⟶ T} {s : S _⦋0⦌} {σ : K ⟶ S}
  (a : (fibre t s : SSet.{u}) _⦋0⦌)

/-- Over a vertex, the pairs with a vertex above it. -/
noncomputable def fibrePairs (σ : K ⟶ S) : (fibre σ s : SSet.{u}) ⟶ matchedPairs σ t :=
  have h : (fibre σ s).ι ≫ σ = SSet.const ((fibre t s).ι.app _ a) ≫ t := by
    rw [fibre_ι_comp, const_comp, ← NatTrans.comp_app_apply, fibre_ι_comp]
    exact congrArg SSet.const ((congrArg (fun θ : ⦋0⦌ ⟶ ⦋0⦌ => S.map θ.op s)
      (Subsingleton.elim _ _)).trans (Functor.map_id_apply S _ s)).symm
  Subcomplex.lift
    (CartesianMonoidalCategory.lift (fibre σ s).ι (SSet.const ((fibre t s).ι.app _ a))) (by
      rintro n _ ⟨x, rfl⟩
      exact mem_matchedPairs.2 (ConcreteCategory.congr_hom (NatTrans.congr_app h n) x))

/-- Their second component is the vertex. -/
theorem fibrePairs_snd : fibrePairs a σ ≫ (matchedPairs σ t).ι ≫ snd _ _ =
    SSet.const ((fibre t s).ι.app _ a) :=
  (Subcomplex.lift_ι_assoc _ _ _).trans (lift_snd _ _)

/-- Their first component is the given object. -/
theorem fibrePairs_fst : fibrePairs a σ ≫ (matchedPairs σ t).ι ≫ fst _ _ = (fibre σ s).ι :=
  (Subcomplex.lift_ι_assoc _ _ _).trans (lift_fst _ _)

variable (g : (matchedPairs σ t : SSet.{u}) ⟶ E) (hg : g ≫ p = (matchedPairs σ t).ι ≫ snd _ _)

/-- The value above a vertex of a map on pairs. -/
noncomputable def pairValue : (fibre σ s : SSet.{u}) ⟶ fibre p ((fibre t s).ι.app _ a) :=
  Subcomplex.lift (fibrePairs a σ ≫ g) (range_le_fibre _ _ _ (by
    rw [Category.assoc, hg, fibrePairs_snd]))

theorem pairValue_ι : pairValue a g hg ≫ (fibre p _).ι = fibrePairs a σ ≫ g :=
  Subcomplex.lift_ι _ _

/-- **The value at a vertex** of the sections given by a map on pairs. -/
theorem fibreMap_lift_fibreValue :
    fibreMap (lift g hg) (lift_proj g hg) s ≫ fibreValue a = pairValue a g hg := by
  refine (cancel_mono (fibre _ _).ι).1
    (SSet.hom_ext fun n => ConcreteCategory.hom_ext _ _ fun z => ?_)
  have h : ((fibre σ s).ι.app n z, (SSet.const ((fibre t s).ι.app _ a)).app n z) ∈
    (matchedPairs σ t).obj n := ((fibrePairs a σ).app n z).2
  exact eval_lift g hg _ _ h.symm h

end Lift

end SatakeTheory.SectionFamily
