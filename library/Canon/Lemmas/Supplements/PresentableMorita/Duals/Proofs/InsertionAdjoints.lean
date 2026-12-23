import Canon.Lemmas.InfinityCat.Operators.Evaluation
import Canon.Lemmas.InfinityCat.Operators.UnderlyingFamilies
import Canon.Lemmas.InfinityCat.Stable.CornerChange
import Canon.Lemmas.InfinityCat.Stable.SquareTransfer
import Canon.Lemmas.InfinityCat.Straightening.AssociatedUnique
import Canon.Lemmas.Supplements.PresentableMorita.Duals.BarInsertions
import Canon.Lemmas.Supplements.PresentableMorita.Duals.Proofs.SmallInsertions
import Canon.Lemmas.Supplements.PresentableMorita.Duals.WordAlgebras

/-!
# Insertions of small objects are right adjointable

Let a family `B` over `Δ[1]` of presentable infinity-categories consist of presheaves on small ones,
which do not vary, and of one more member `L`.  Small objects of the former give a functor from `L`
to the tensor product of the family.  It is right adjointable.

## Main results

* `Supplements.PrLModel.isAdjointableArrow_insertion`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace InfinityCat

variable {V : SSet.{u}}

/-- The value of a family at a vertex. -/
theorem evalAt_app_vertex_eq {K : SSet.{u}} (k : K _⦋0⦌) (x : ((ihom K).obj V) _⦋0⦌) :
    (SSet.evalAt V k).app _ x = (homOfVertex x).app _ k := by
  have h := congrArg SSet.yonedaEquiv (comp_evalAt (SSet.yonedaEquiv.symm x) k)
  have e : SSet.yonedaEquiv (SSet.yonedaEquiv.symm x ≫ SSet.evalAt V k) =
      (SSet.evalAt V k).app _ x :=
    congrArg ((SSet.evalAt V k).app _) (SSet.yonedaEquiv.apply_symm_apply x)
  refine e.symm.trans (h.trans ?_)
  refine congrArg ((MonoidalClosed.uncurry (SSet.yonedaEquiv.symm x)).app _) (Prod.ext ?_ ?_)
  · exact SSet.const_app_vertex k (SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u})))
  · exact stdSimplex.objEquiv.injective (SimplexCategory.isTerminalZero.hom_ext _ _)

/-- A family over `Δ[1]`, as an edge. -/
def shapeEdge (x : ((ihom (Δ[1] : SSet.{u})).obj V) _⦋0⦌) :
    Edge ((SSet.evalAt V (stdSimplex.obj₀Equiv.symm 0)).app _ x)
      ((SSet.evalAt V (stdSimplex.obj₀Equiv.symm 1)).app _ x) :=
  Edge.mk (SSet.yonedaEquiv (homOfVertex x))
    ((δ_naturality_apply (homOfVertex x) 1 _).symm.trans
      ((congrArg ((homOfVertex x).app _)
        (SSet.stdSimplex.ext _ _ fun l => by fin_cases l; rfl)).trans
        (evalAt_app_vertex_eq _ x).symm))
    ((δ_naturality_apply (homOfVertex x) 0 _).symm.trans
      ((congrArg ((homOfVertex x).app _)
        (SSet.stdSimplex.ext _ _ fun l => by fin_cases l; rfl)).trans
        (evalAt_app_vertex_eq _ x).symm))

/-- Arrows between families are squares. -/
theorem shapeEdge_naturality [Quasicategory V] {x y : ((ihom (Δ[1] : SSet.{u})).obj V) _⦋0⦌}
    (e : Edge x y) :
    HomotopyCategory.homMk (e.map (SSet.evalAt V (stdSimplex.obj₀Equiv.symm 0))).toTruncated ≫
        HomotopyCategory.homMk (shapeEdge y).toTruncated =
      HomotopyCategory.homMk (shapeEdge x).toTruncated ≫
        HomotopyCategory.homMk (e.map (SSet.evalAt V
          (stdSimplex.obj₀Equiv.symm 1))).toTruncated := by
  let s : Δ[1] ⟶ (ihom (Δ[1] : SSet.{u})).obj V := SSet.yonedaEquiv.symm e.edge
  let z : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ V := familyHomotopy s
  have r (i : Fin 2) : z.app _ (unitSquareEdge 0 i 1 i (by decide) le_rfl).edge =
      (SSet.evalAt V (stdSimplex.obj₀Equiv.symm i)).app _ e.edge := by
    refine Eq.trans (congrArg (z.app _) (Prod.ext (SSet.stdSimplex.ext _ _ fun l => ?_)
      (SSet.stdSimplex.ext _ _ fun l => ?_)))
        ((familyHomotopy_end s (SSet.yonedaEquiv (𝟙 _)) i).trans
        (congrArg _ (SSet.yonedaEquiv_symm_app_id e.edge))) <;> fin_cases l <;> rfl
  have c (i : Fin 2) {v} (hv : s.app _ (stdSimplex.obj₀Equiv.symm i) = v) :
      z.app _ (unitSquareEdge i 0 i 1 le_rfl (by decide)).edge = (shapeEdge v).edge := by
    subst hv
    refine Eq.trans (congrArg (z.app _) (Prod.ext (SSet.stdSimplex.ext _ _ fun l => ?_)
      (SSet.stdSimplex.ext _ _ fun l => ?_))) (familyHomotopy_side s _) <;> fin_cases l <;> rfl
  have hx : s.app _ (stdSimplex.obj₀Equiv.symm 0) = x := (yonedaEquiv_symm_app_zero _).trans
    e.src_eq
  have hy : s.app _ (stdSimplex.obj₀Equiv.symm 1) = y := (yonedaEquiv_symm_app_one _).trans e.tgt_eq
  have t₁ := (unitSquareTriangle 1 0).map z
  have t₀ := (unitSquareTriangle 0 1).map z
  let d : Edge ((SSet.evalAt V (stdSimplex.obj₀Equiv.symm 0)).app _ x)
      ((SSet.evalAt V (stdSimplex.obj₀Equiv.symm 1)).app _ y) := Edge.mk (V.δ 1 t₁.simplex)
    ((V.δ_comp_δ_self_apply (i := (1 : Fin 2)) _).trans ((congrArg _ (t₁.d₂.trans (r 0))).trans
      (e.map (SSet.evalAt V _)).src_eq))
    ((V.δ_comp_δ_self_apply (i := (0 : Fin 2)) _).symm.trans
      ((congrArg _ (t₁.d₀.trans (c 1 hy))).trans
      (shapeEdge y).tgt_eq))
  refine ((TwoCells.nonempty_compStruct_iff (e.map (SSet.evalAt V _)) (shapeEdge y) d).1
    ⟨Edge.CompStruct.mk t₁.simplex
    (t₁.d₂.trans (r 0)) (t₁.d₀.trans (c 1 hy)) rfl⟩).trans
      ((TwoCells.nonempty_compStruct_iff (shapeEdge x) (e.map (SSet.evalAt V _)) d).1
        ⟨Edge.CompStruct.mk t₀.simplex
        (t₀.d₂.trans (c 0 hx)) (t₀.d₀.trans (r 1)) (t₀.d₁.trans t₁.d₁.symm)⟩).symm

/-- The edge of a constant family. -/
theorem shapeEdge_const (z : V _⦋0⦌) :
    (shapeEdge ((MonoidalClosed.curry (snd Δ[1] V)).app _ z)).edge = V.σ 0 z := by
  have h : homOfVertex ((MonoidalClosed.curry (snd Δ[1] V)).app _ z) = SSet.const z := by
    rw [homOfVertex_app, MonoidalClosed.uncurry_curry]
    exact lift_snd _ _
  exact (congrArg SSet.yonedaEquiv h).trans
    (InfinityCat.const_app_one (A := Δ[1]) z (SSet.yonedaEquiv (𝟙 _)))

end InfinityCat

namespace Supplements.PrLModel

open InfinityCat InfinityCat.Operators

variable (S : PrLModel) {n : ℕ}

/-- One end of a family. -/
abbrev familyEnd (i : Fin 2) : S.families.total ⟶ S.V :=
  pointwiseFun S.monoidal Δ[1] ≫ SSet.evalAt S.V (stdSimplex.obj₀Equiv.symm i)

/-- An arrow of families is *pointwise coCartesian* if it is so at both ends. -/
def IsPointwiseCoCartesian (e : S.families.total _⦋1⦌) : Prop :=
  ∀ i, IsCoCartesianEdge S.proj ((S.familyEnd i).app _ e)

variable {S}

/-- The ends of a family lie over the same pointed set. -/
theorem proj_familyEnd (i : Fin 2) {m : SimplexCategoryᵒᵖ} (z : S.families.total.obj m) :
    S.proj.app m ((S.familyEnd i).app m z) = S.families.proj.app m z :=
  ConcreteCategory.congr_hom (NatTrans.congr_app ((congrArg (· ≫ S.proj)
    (pointwiseFun_comp_evalAt S.monoidal Δ[1] (stdSimplex.obj₀Equiv.symm i))).trans
      (pointwiseEvalMap_proj S.monoidal Δ[1] _)) m) z

/-- Families can be pushed forward. -/
theorem exists_pushforward (x : S.families.total _⦋0⦌) (f : NFin.{1} _⦋1⦌)
    (hf : NFin.{1}.δ 1 f = S.families.proj.app _ x) :
    ∃ (y : S.families.total _⦋0⦌) (e : Edge x y), S.families.proj.app _ e.edge = f ∧
      S.IsPointwiseCoCartesian e.edge ∧ IsCoCartesianEdge S.families.proj e.edge := by
  obtain ⟨e, he₁, he, hc⟩ := exists_pointwise_lift S.monoidal Δ[1] x f hf
  refine ⟨_, Edge.mk e he₁ rfl, he, fun i => ?_, isCoCartesianEdge_pointwise S.monoidal Δ[1] e hc⟩
  refine (congrArg (IsCoCartesianEdge S.proj) ?_).mpr (hc (stdSimplex.obj₀Equiv.symm i))
  refine Eq.trans ?_ (pointwiseEvalMap_app_edge S.monoidal Δ[1] _ e)
  exact congrArg (fun f => f.app (op ⦋1⦌) e)
    (pointwiseFun_comp_evalAt S.monoidal Δ[1] (stdSimplex.obj₀Equiv.symm i))

/-- Arrows of families factor through coCartesian ones. -/
theorem exists_factorisation {x y z : S.families.total _⦋0⦌} {e : Edge x y} {f : Edge x z}
    (he : IsCoCartesianEdge S.families.proj e.edge)
    (hf : S.families.proj.app _ f.edge = S.families.proj.app _ e.edge) :
    ∃ g : Edge y z, Nonempty (Edge.CompStruct e g f) ∧
      S.families.proj.app _ g.edge = NFin.{1}.σ 0 (S.families.proj.app _ z) := by
  obtain ⟨T, T₂, T₁, hT⟩ := he.exists_two_simplex f.edge (f.src_eq.trans e.src_eq.symm)
    (NFin.{1}.σ 1 (S.families.proj.app _ e.edge)) (NFin.{1}.δ_comp_σ_succ_apply (1 : Fin 2) _)
    ((NFin.{1}.δ_comp_σ_self_apply (1 : Fin 2) _).trans hf.symm)
  refine ⟨Edge.mk (S.families.total.δ 0 T)
    ((S.families.total.δ_comp_δ_apply (i := (0 : Fin 2)) (j := 1) (Fin.zero_le _) T).symm.trans
      ((congrArg _ T₂).trans e.tgt_eq))
    ((S.families.total.δ_comp_δ_self_apply (i := (0 : Fin 2)) T).trans
      ((congrArg _ T₁).trans f.tgt_eq)), ⟨Edge.CompStruct.mk T T₂ rfl T₁⟩, ?_⟩
  refine (δ_naturality_apply S.families.proj 0 T).trans ((congrArg _ hT).trans ?_)
  refine (NFin.{1}.δ_comp_σ_of_le_apply (i := (0 : Fin 2)) (j := 0) (Fin.zero_le _) _).trans
    (congrArg (NFin.{1}.σ 0) ?_)
  rw [← hf, ← δ_naturality_apply, f.tgt_eq]

/-- The arrow below a composite with an arrow over an identity, on the left. -/
theorem proj_of_first {x y z : S.families.total _⦋0⦌} {e : Edge x y} {f : Edge y z} {g : Edge x z}
    (t : Edge.CompStruct e f g) {s} (he : S.families.proj.app _ e.edge = NFin.{1}.σ 0 s) :
    S.families.proj.app _ g.edge = S.families.proj.app _ f.edge := by
  rw [← t.d₁, ← t.d₀, δ_naturality_apply, δ_naturality_apply]
  exact NFin.δ_one_of_first _ ((δ_naturality_apply S.families.proj 2 _).symm.trans
    ((congrArg _ t.d₂).trans he))

/-- The arrow below a composite with an arrow over an identity, on the right. -/
theorem proj_of_last {x y z : S.families.total _⦋0⦌} {e : Edge x y} {f : Edge y z} {g : Edge x z}
    (t : Edge.CompStruct e f g) {s} (hf : S.families.proj.app _ f.edge = NFin.{1}.σ 0 s) :
    S.families.proj.app _ g.edge = S.families.proj.app _ e.edge := by
  rw [← t.d₁, ← t.d₂, δ_naturality_apply, δ_naturality_apply]
  exact NFin.δ_one_of_last _ ((δ_naturality_apply S.families.proj 0 _).symm.trans
    ((congrArg _ t.d₀).trans hf))

variable (S) in
/-- A letter of `B` that does not vary, and a small object of it, which the arrow `e` inserts. -/
structure SmallLetter (F : PresheafFunctor S.proj S.toPrL) {L B : S.families.total _⦋0⦌}
  (e : Edge L B)
    {o : CatInftyTimes.{0} _⦋0⦌}
    (u : Edge L ((pointwiseConstMap S.monoidal Δ[1]).app _ (F.functor.app _ o))) (k : Fin n) where
  /-- The small infinity-category. -/
  letter : CatInftyTimes.{0} _⦋0⦌
  /-- It has one member. -/
  proj_letter : CatInftyTimes.proj.app _ letter = NFin.pt 1
  /-- The object. -/
  object : Edge o letter
  /-- The projection to the letter. -/
  projection : Edge B ((pointwiseConstMap S.monoidal Δ[1]).app _ (F.functor.app _ letter))
  /-- The projection lies over that to the point. -/
  proj_projection : S.families.proj.app _ projection.edge = (NFin.rho n k).edge
  /-- It is a projection at both ends. -/
  isPointwiseCoCartesian : S.IsPointwiseCoCartesian projection.edge
  /-- The arrow inserts the object. -/
  comp_eq : HomotopyCategory.homMk e.toTruncated ≫ HomotopyCategory.homMk projection.toTruncated =
    HomotopyCategory.homMk u.toTruncated ≫ HomotopyCategory.homMk
      (object.map (F.functor ≫ pointwiseConstMap S.monoidal Δ[1])).toTruncated

/-- The entries of pushed forward objects that are units do not vary. -/
theorem isInvertibleEntry_of_unit {k : Fin n} {x₀ x₁ y₀ y₁ : S.V _⦋0⦌} {χ₀ : Edge x₀ y₀}
    {χ₁ : Edge x₁ y₁} {f : Edge x₀ x₁} {g : Edge y₀ y₁}
    (h : HomotopyCategory.homMk χ₀.toTruncated ≫ HomotopyCategory.homMk g.toTruncated =
      HomotopyCategory.homMk f.toTruncated ≫ HomotopyCategory.homMk χ₁.toTruncated)
    (hχ : IsCoCartesianEdge S.proj χ₀.edge) {v o : S.V _⦋0⦌} {r : Edge y₁ v} {u : Edge o v}
    {u₁ : Edge x₁ o} (hr : S.proj.app _ r.edge = (NFin.rho n k).edge)
    (hrc : IsCoCartesianEdge S.proj r.edge) (ho : S.proj.app _ o = NFin.pt 0)
    (hu : IsCoCartesianEdge S.proj u.edge)
    (hru : HomotopyCategory.homMk χ₁.toTruncated ≫ HomotopyCategory.homMk r.toTruncated =
      HomotopyCategory.homMk u₁.toTruncated ≫ HomotopyCategory.homMk u.toTruncated) :
    IsInvertibleEntry S.proj k g.edge := by
  have hS := S.isSymmetricMonoidal.isCoCartesianFibration
  have : Quasicategory NFin.{1} := inferInstanceAs (Quasicategory (nerve FinPtd.{1}))
  have : Quasicategory S.V :=
    have := hS.1
    quasicategory_of_innerFibration S.proj
  obtain ⟨m, hm⟩ := TwoCells.exists_homMk_eq (HomotopyCategory.homMk f.toTruncated ≫
    HomotopyCategory.homMk u₁.toTruncated)
  obtain ⟨z, hz⟩ := TwoCells.exists_homMk_eq (HomotopyCategory.homMk m.toTruncated ≫
    HomotopyCategory.homMk u.toTruncated)
  obtain ⟨tz⟩ := (TwoCells.nonempty_compStruct_iff m u z).2 hz.symm
  obtain ⟨s, hs⟩ := TwoCells.exists_homMk_eq (HomotopyCategory.homMk g.toTruncated ≫
    HomotopyCategory.homMk r.toTruncated)
  obtain ⟨ts⟩ := (TwoCells.nonempty_compStruct_iff g r s).2 hs.symm
  obtain ⟨t⟩ := (TwoCells.nonempty_compStruct_iff χ₀ s z).2 (by
    rw [hs, ← Category.assoc, h, Category.assoc, hru, hz, hm, Category.assoc])
  refine isInvertibleEntry_of_exists hS.1 ts hr hrc ?_
  rw [← t.d₀]
  refine IsCoCartesianEdge.second_of_triangle hS.1 t.simplex (t.d₂.symm ▸ hχ) ?_
  rw [t.d₁, ← tz.d₁]
  exact IsCoCartesianEdge.long_of_triangle hS.1 tz.simplex
    (tz.d₂.symm ▸ S.isSymmetricMonoidal.isCoCartesianEdge_of_target_zero (by rw [m.tgt_eq, ho]))
    (tz.d₀.symm ▸ hu)

/-- The ends of a constant family. -/
theorem familyEnd_constMap (i : Fin 2) {m : SimplexCategoryᵒᵖ} (z : S.V.obj m) :
    (S.familyEnd i).app m ((pointwiseConstMap S.monoidal Δ[1]).app m z) = z :=
  ConcreteCategory.congr_hom (NatTrans.congr_app ((congrArg (pointwiseConstMap S.monoidal Δ[1] ≫ ·)
    (pointwiseFun_comp_evalAt S.monoidal Δ[1] (stdSimplex.obj₀Equiv.symm i))).trans
      (pointwiseConstMap_evalMap S.monoidal Δ[1] _)) m) z

/-- The edge of a constant family is coCartesian. -/
theorem isCoCartesianEdge_shapeEdge_const (z : S.V _⦋0⦌) : IsCoCartesianEdge S.proj (shapeEdge
    ((pointwiseFun S.monoidal Δ[1]).app _ ((pointwiseConstMap S.monoidal Δ[1]).app _ z))).edge := by
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app
    (pointwiseConstMap_fst S.monoidal Δ[1]) (op ⦋0⦌)) z
  refine (congrArg (IsCoCartesianEdge S.proj) ((congrArg (fun x => (shapeEdge x).edge) h).trans
    (shapeEdge_const z))).mpr ?_
  have : Quasicategory NFin.{1} := inferInstanceAs (Quasicategory (nerve FinPtd.{1}))
  exact isCoCartesianEdge_σ S.isSymmetricMonoidal.isCoCartesianFibration.1 z

/-- The edge of a family of families lies over an identity. -/
theorem proj_shapeEdge (x : S.families.total _⦋0⦌) :
    S.proj.app _ (shapeEdge ((pointwiseFun S.monoidal Δ[1]).app _ x)).edge =
      NFin.{1}.σ 0 (S.families.proj.app _ x) := by
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app
    (pointwiseFun_comp S.monoidal Δ[1]) (op ⦋0⦌)) x
  refine Eq.trans ?_ ((congrArg (fun x => (shapeEdge x).edge) h).trans (shapeEdge_const _))
  refine (SSet.yonedaEquiv_comp _ _).symm.trans (congrArg SSet.yonedaEquiv ?_)
  exact (homOfVertex_map S.proj _).symm

namespace SmallLetter

variable {F : PresheafFunctor S.proj S.toPrL} {L R B : S.families.total _⦋0⦌} {e : Edge L B}
  {o : CatInftyTimes.{0} _⦋0⦌}
  {u : Edge L ((pointwiseConstMap S.monoidal Δ[1]).app _ (F.functor.app _ o))} {k : Fin n}
  (K : S.SmallLetter F e u k)

include K in
/-- The letter of `B` does not vary. -/
theorem isInvertibleEntry : IsInvertibleEntry S.proj k
    (shapeEdge ((pointwiseFun S.monoidal Δ[1]).app _ B)).edge := by
  have hS := S.isSymmetricMonoidal.isCoCartesianFibration
  have : Quasicategory NFin.{1} := inferInstanceAs (Quasicategory (nerve FinPtd.{1}))
  have : Quasicategory S.V :=
    have := hS.1
    quasicategory_of_innerFibration S.proj
  have h := shapeEdge_naturality (K.projection.map (pointwiseFun S.monoidal Δ[1]))
  obtain ⟨s, hs⟩ := TwoCells.exists_homMk_eq (HomotopyCategory.homMk
    (shapeEdge ((pointwiseFun S.monoidal Δ[1]).app _ B)).toTruncated ≫ HomotopyCategory.homMk
      ((K.projection.map (pointwiseFun S.monoidal Δ[1])).map
        (SSet.evalAt S.V (stdSimplex.obj₀Equiv.symm 1))).toTruncated)
  obtain ⟨ts⟩ := (TwoCells.nonempty_compStruct_iff _ _ s).2 hs.symm
  obtain ⟨t⟩ := (TwoCells.nonempty_compStruct_iff _ _ s).2 (h.trans hs.symm)
  refine isInvertibleEntry_of_exists hS.1 ts
    ((proj_familyEnd 1 K.projection.edge).trans K.proj_projection) (K.isPointwiseCoCartesian 1) ?_
  rw [← t.d₁]
  exact IsCoCartesianEdge.long_of_triangle hS.1 t.simplex
    (t.d₂.symm ▸ K.isPointwiseCoCartesian 0) (t.d₀.symm ▸ isCoCartesianEdge_shapeEdge_const _)

variable {χ : Edge L R} {ε : Edge R B} (t : Edge.CompStruct χ ε e)
  (hχ : S.IsPointwiseCoCartesian χ.edge)
  (hε : S.families.proj.app _ ε.edge = NFin.{1}.σ 0 (NFin.pt n))
  (ho : CatInftyTimes.proj.app _ o = NFin.pt 0)
include K t hχ hε ho

/-- The functor at the letter has a good right adjoint. -/
theorem exists_hasAdjointAt (i : Fin 2) : S.HasAdjointAt k ((S.familyEnd i).app _ ε.edge) ∧
    ∃ (v : S.V _⦋0⦌) (r : Edge ((S.familyEnd i).app _ R) v) (o' : S.V _⦋0⦌) (u : Edge o' v)
      (u₁ : Edge ((S.familyEnd i).app _ L) o'), S.proj.app _ r.edge = (NFin.rho n k).edge ∧
        IsCoCartesianEdge S.proj r.edge ∧ S.proj.app _ o' = NFin.pt 0 ∧
          IsCoCartesianEdge S.proj u.edge ∧ HomotopyCategory.homMk
            (χ.map (S.familyEnd i)).toTruncated ≫
            HomotopyCategory.homMk r.toTruncated =
              HomotopyCategory.homMk u₁.toTruncated ≫ HomotopyCategory.homMk u.toTruncated := by
  have hD := S.families.3.isCoCartesianFibration
  have : Quasicategory NFin.{1} := inferInstanceAs (Quasicategory (nerve FinPtd.{1}))
  have : Quasicategory S.families.total :=
    have := hD.1
    quasicategory_of_innerFibration S.families.proj
  obtain ⟨g, hg⟩ := TwoCells.exists_homMk_eq (HomotopyCategory.homMk e.toTruncated ≫
    HomotopyCategory.homMk K.projection.toTruncated)
  obtain ⟨a⟩ := (TwoCells.nonempty_compStruct_iff _ _ g).2 hg.symm
  obtain ⟨b⟩ := (TwoCells.nonempty_compStruct_iff _ _ g).2 (K.comp_eq.symm.trans hg.symm)
  have a' := a.map (S.familyEnd i)
  have b' := b.map (S.familyEnd i)
  have c (z : S.V _⦋0⦌) := familyEnd_constMap i z
  let r' : Edge ((S.familyEnd i).app _ B) (F.functor.app _ K.letter) :=
    (K.projection.map (S.familyEnd i)).ofEq rfl (c _)
  let u' : Edge ((S.familyEnd i).app _ L) (F.functor.app _ o) := (u.map (S.familyEnd i)).ofEq rfl
    (c _)
  let g' : Edge ((S.familyEnd i).app _ L) (F.functor.app _ K.letter) :=
    (g.map (S.familyEnd i)).ofEq rfl (c _)
  exact hasAdjointAt_of_small F (t.map (S.familyEnd i)) (hχ i) ((proj_familyEnd i _).trans hε) ho
    K.proj_letter K.object (r' := r') ((proj_familyEnd i _).trans K.proj_projection)
    (K.isPointwiseCoCartesian i) (u₁ := u') (g := g')
      (Edge.CompStruct.mk a'.simplex a'.d₂ a'.d₀ a'.d₁)
    (Edge.CompStruct.mk b'.simplex b'.d₂ (b'.d₀.trans (familyEnd_constMap i _)) b'.d₁)

/-- The letter of the source does not vary. -/
theorem isInvertibleEntry_source : IsInvertibleEntry S.proj k
    (shapeEdge ((pointwiseFun S.monoidal Δ[1]).app _ R)).edge := by
  have : Quasicategory NFin.{1} := inferInstanceAs (Quasicategory (nerve FinPtd.{1}))
  have : Quasicategory S.V :=
    have := S.isSymmetricMonoidal.isCoCartesianFibration.1
    quasicategory_of_innerFibration S.proj
  obtain ⟨-, v, r, o', u, u₁, hr, hrc, ho', hu, h⟩ := K.exists_hasAdjointAt t hχ hε ho 1
  exact isInvertibleEntry_of_unit (shapeEdge_naturality (χ.map (pointwiseFun S.monoidal Δ[1])))
    (hχ 0) hr hrc ho' hu h

end SmallLetter

/-- The last letter: an arrow with a left inverse on it. -/
theorem isInvertibleEntry_last {L R B : S.families.total _⦋0⦌} {e : Edge L B} {χ : Edge L R}
    {ε : Edge R B} (t : Edge.CompStruct χ ε e) (hχ : S.IsPointwiseCoCartesian χ.edge) {l : Edge B L}
    {k : Fin n} (hl : S.families.proj.app _ l.edge = (NFin.rho n k).edge)
    (hlc : S.IsPointwiseCoCartesian l.edge)
    (el : HomotopyCategory.homMk e.toTruncated ≫ HomotopyCategory.homMk l.toTruncated = 𝟙 _)
    (i : Fin 2) : IsInvertibleEntry S.proj k ((S.familyEnd i).app _ ε.edge) := by
  have hS := S.isSymmetricMonoidal.isCoCartesianFibration
  have hD := S.families.3.isCoCartesianFibration
  have : Quasicategory NFin.{1} := inferInstanceAs (Quasicategory (nerve FinPtd.{1}))
  have : Quasicategory S.families.total :=
    have := hD.1
    quasicategory_of_innerFibration S.families.proj
  obtain ⟨s, hs⟩ := TwoCells.exists_homMk_eq (HomotopyCategory.homMk ε.toTruncated ≫
    HomotopyCategory.homMk l.toTruncated)
  obtain ⟨ts⟩ := (TwoCells.nonempty_compStruct_iff ε l s).2 hs.symm
  obtain ⟨w⟩ := (TwoCells.nonempty_compStruct_iff χ s (Edge.id L)).2 (by
    rw [hs, ← Category.assoc, (TwoCells.nonempty_compStruct_iff _ _ _).1 ⟨t⟩, el]
    exact (HomotopyCategory.homMk_id _).symm)
  refine isInvertibleEntry_of_exists hS.1 (ts.map (S.familyEnd i)) ((proj_familyEnd i _).trans hl)
    (hlc i) ?_
  have w' := w.map (S.familyEnd i)
  rw [← w'.d₀]
  refine IsCoCartesianEdge.second_of_triangle hS.1 w'.simplex (w'.d₂.symm ▸ hχ i) ?_
  rw [w'.d₁, Edge.map_id]
  exact isCoCartesianEdge_σ hS.1 _

/-- **Insertions of small objects are right adjointable.**  Let `B` be a family with the last letter
`a`, whose other letters are presheaves on small infinity-categories and do not vary, and let `b` be
its tensor product.  An arrow `a ⟶ B` that is the identity on `a` and small objects of the other
letters gives a right adjointable arrow `a ⟶ b`. -/
theorem isAdjointableArrow_insertion (F : PresheafFunctor S.proj S.toPrL)
    (hq' : IsCoCartesianFibration (opFunctor.map S.objectsProj))
    {a b : ((ihom (Δ[1] : SSet.{1})).obj (underlying S.proj : SSet.{1})) _⦋0⦌} {v : Edge a b}
    {B : S.families.total _⦋0⦌} {e : Edge ((underlyingFamilies S.monoidal Δ[1]).app _ a) B}
    {φ : Edge B ((underlyingFamilies S.monoidal Δ[1]).app _ b)}
    (hv : HomotopyCategory.homMk (v.map (underlyingFamilies S.monoidal Δ[1])).toTruncated =
      HomotopyCategory.homMk e.toTruncated ≫ HomotopyCategory.homMk φ.toTruncated)
    (hφ : S.families.proj.app _ φ.edge = (NFin.fold (n + 1)).edge)
    (hφc : S.IsPointwiseCoCartesian φ.edge)
    {l : Edge B ((underlyingFamilies S.monoidal Δ[1]).app _ a)}
    (hl : S.families.proj.app _ l.edge = (NFin.rho (n + 1) (Fin.last n)).edge)
    (hlc : S.IsPointwiseCoCartesian l.edge)
    (el : HomotopyCategory.homMk e.toTruncated ≫ HomotopyCategory.homMk l.toTruncated = 𝟙 _)
    {o : CatInftyTimes.{0} _⦋0⦌} (ho : CatInftyTimes.proj.app _ o = NFin.pt 0)
    {u : Edge ((underlyingFamilies S.monoidal Δ[1]).app _ a)
      ((pointwiseConstMap S.monoidal Δ[1]).app _ (F.functor.app _ o))}
    (K : ∀ k : Fin n, Nonempty (S.SmallLetter F e u k.castSucc)) :
    IsAdjointableArrow S.objectsProj v := by
  have hq : IsCoCartesianFibration S.objectsProj := isCoCartesianFibration_catElementsProj _
  have hD := S.families.3.isCoCartesianFibration
  have : Quasicategory NFin.{1} := inferInstanceAs (Quasicategory (nerve FinPtd.{1}))
  have : Quasicategory S.families.total :=
    have := hD.1
    quasicategory_of_innerFibration S.families.proj
  have : Quasicategory S.V :=
    have := S.isSymmetricMonoidal.isCoCartesianFibration.1
    quasicategory_of_innerFibration S.proj
  have : Quasicategory (underlying S.proj : SSet.{1}) :=
    have := S.isSymmetricMonoidal.isCoCartesianFibration.1
    quasicategory_fibre S.proj _
  let Q := (ihom (Δ[1] : SSet.{1})).obj (underlying S.proj : SSet.{1})
  let J := underlyingFamilies S.monoidal Δ[1]
  have comp {x y z : S.families.total _⦋0⦌} {f : Edge x y} {g : Edge y z} {h : Edge x z}
      (t : Edge.CompStruct f g h) := (TwoCells.nonempty_compStruct_iff f g h).1 ⟨t⟩
  have pB : S.families.proj.app _ B = NFin.pt (n + 1) := by
    rw [← φ.src_eq, δ_naturality_apply, hφ]
    exact (NFin.fold (n + 1)).src_eq
  have pb : S.families.proj.app _ (J.app _ b) = NFin.pt 1 := by
    rw [← φ.tgt_eq, δ_naturality_apply, hφ]
    exact (NFin.fold (n + 1)).tgt_eq
  -- the last letter, with units
  obtain ⟨R, χ, hχp, hχ, hχD⟩ := exists_pushforward _ (S.families.proj.app _ e.edge)
    (by rw [← δ_naturality_apply, e.src_eq])
  obtain ⟨ε, ⟨t⟩, hε⟩ := exists_factorisation hχD (f := e) hχp.symm
  rw [pB] at hε
  have pR : S.families.proj.app _ R = NFin.pt (n + 1) := by
    rw [← ε.src_eq, δ_naturality_apply, hε]
    exact δ_comp_σ_succ_apply (0 : Fin 1) _
  -- the tensor products
  obtain ⟨m, hm⟩ := TwoCells.exists_homMk_eq (HomotopyCategory.homMk ε.toTruncated ≫
    HomotopyCategory.homMk φ.toTruncated)
  obtain ⟨tm⟩ := (TwoCells.nonempty_compStruct_iff ε φ m).2 hm.symm
  obtain ⟨T, ψ, hψp, hψ, hψD⟩ := exists_pushforward R (NFin.fold (n + 1)).edge
    ((NFin.fold (n + 1)).src_eq.trans pR.symm)
  obtain ⟨δ, ⟨tδ⟩, hδ⟩ := exists_factorisation hψD (f := m)
    (((proj_of_first tm hε).trans hφ).trans hψp.symm)
  rw [pb] at hδ
  obtain ⟨θ, hθ⟩ := TwoCells.exists_homMk_eq (HomotopyCategory.homMk χ.toTruncated ≫
    HomotopyCategory.homMk ψ.toTruncated)
  obtain ⟨tθ⟩ := (TwoCells.nonempty_compStruct_iff χ ψ θ).2 hθ.symm
  obtain ⟨w⟩ := (TwoCells.nonempty_compStruct_iff θ δ (v.map J)).2 (by
    rw [hθ, Category.assoc, comp tδ, hm, ← Category.assoc, comp t]
    exact hv.symm)
  have hvJ : S.families.proj.app _ (v.map J).edge = NFin.{1}.σ 0 (NFin.pt 1) :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app
      (underlyingFamilies_comp_proj S.monoidal Δ[1]) (op ⦋1⦌)) v.edge).trans
        (InfinityCat.const_app_one _ _)
  have hθp := (proj_of_last w hδ).symm.trans hvJ
  -- the same for families of single members
  have hc (i : Fin 3) : NFin.{1}.δ i (SSet.yonedaEquiv (SSet.const (NFin.pt 1) : Δ[2] ⟶ _)) =
      NFin.{1}.σ 0 (NFin.pt 1) := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, comp_const]
    exact InfinityCat.const_app_one (A := Δ[1]) (NFin.pt 1) (SSet.yonedaEquiv (𝟙 _))
  obtain ⟨h, hh⟩ := exists_comp_underlyingFamilies S.monoidal Δ[1]
    (SSet.yonedaEquiv.symm w.simplex) (SSet.yonedaEquiv.injective (by
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      refine NFin.ext_two ?_ ?_
      · exact (δ_naturality_apply S.families.proj 2 _).symm.trans
          ((congrArg _ w.d₂).trans (hθp.trans (hc 2).symm))
      · exact (δ_naturality_apply S.families.proj 0 _).symm.trans
          ((congrArg _ w.d₀).trans (hδ.trans (hc 0).symm))))
  obtain ⟨y, hy⟩ : ∃ y : Q _⦋2⦌, J.app _ y = w.simplex := ⟨SSet.yonedaEquiv h, by
    rw [← SSet.yonedaEquiv_comp, hh, Equiv.apply_symm_apply]⟩
  have inj {m : SimplexCategoryᵒᵖ} : Function.Injective (J.app m) :=
    (mono_iff_injective _).1 ((NatTrans.mono_iff_mono_app J).1 inferInstance m)
  have hy₁ : Q.δ 1 y = v.edge := inj ((δ_naturality_apply J 1 y).trans
    ((congrArg _ hy).trans w.d₁))
  let θ₀ : Edge a (Q.δ 0 (Q.δ 2 y)) := Edge.mk (Q.δ 2 y)
    ((Q.δ_comp_δ_apply (i := (1 : Fin 2)) (j := 1) le_rfl y).trans
      ((congrArg _ hy₁).trans v.src_eq)) rfl
  let δ₀ : Edge (Q.δ 0 (Q.δ 2 y)) b := Edge.mk (Q.δ 0 y)
    (Q.δ_comp_δ_apply (i := (0 : Fin 2)) (j := 1) (Fin.zero_le _) y).symm
    ((Q.δ_comp_δ_self_apply (i := (0 : Fin 2)) y).trans ((congrArg _ hy₁).trans v.tgt_eq))
  -- the first arrow is invertible
  have hθc : IsCoCartesianEdge S.families.proj θ.edge := by
    rw [← tθ.d₁]
    exact IsCoCartesianEdge.long_of_triangle hD.1 tθ.simplex (tθ.d₂.symm ▸ hχD) (tθ.d₀.symm ▸ hψD)
  let x : (fibre S.families.proj (NFin.pt 1) : SSet.{1}) _⦋1⦌ :=
    ⟨θ.edge, (Subcomplex.mem_ofSimplex_obj_iff _ _).2 ⟨SimplexCategory.σ 0, hθp.symm⟩⟩
  obtain ⟨j, hj⟩ := exists_comp_underlyingFamilies S.monoidal Δ[1]
    (fibre S.families.proj (NFin.pt 1)).ι (fibre_ι_comp _ _)
  have hθ₀ : IsInvertibleEdge θ₀ := isInvertibleEdge_of_edge_eq (f := (Edge.mk' x).map j)
    (inj ((ConcreteCategory.congr_hom (NatTrans.congr_app hj (op ⦋1⦌)) x).trans
      (w.d₂.symm.trans ((congrArg _ hy.symm).trans (δ_naturality_apply J 2 y).symm))))
    ((Straightening.isInvertibleEdge_fibre hD x hθc).map j)
  -- the second one comes from the letters
  obtain ⟨s, s₁, s₀⟩ := exists_square_map tδ tm
  obtain ⟨eε, eδ, eψ, eφ⟩ := app_unitSquareEdge s₁ s₀
  have v₀ : s.app _ (unitSquareVertex 0 0) = R := by
    rw [← ε.src_eq, ← eε]
    exact ((unitSquareEdge 0 0 1 0).map s).src_eq.symm
  have v₁ : s.app _ (unitSquareVertex 1 0) = B := by
    rw [← ε.tgt_eq, ← eε]
    exact ((unitSquareEdge 0 0 1 0).map s).tgt_eq.symm
  have ev (i : Fin 2) {f : S.families.total _⦋1⦌} {z} (hz : s.app (op ⦋1⦌) z = f) :
      (SSet.evalAt S.V (stdSimplex.obj₀Equiv.symm i)).app _
        ((s ≫ pointwiseFun S.monoidal Δ[1]).app _ z) = (S.familyEnd i).app _ f :=
    congrArg ((S.familyEnd i).app _) hz
  have fam {z w} (hz : s.app (op ⦋0⦌) z = w) : SSet.yonedaEquiv (homOfVertex
      ((s ≫ pointwiseFun S.monoidal Δ[1]).app _ z)) =
        (shapeEdge ((pointwiseFun S.monoidal Δ[1]).app _ w)).edge :=
    congrArg (fun w => SSet.yonedaEquiv (homOfVertex ((pointwiseFun S.monoidal Δ[1]).app _ w))) hz
  refine IsAdjointableArrow.comp hq hq' (IsAdjointableArrow.of_isInvertibleEdge hq hθ₀)
    (isAdjointableArrow_tensor (n := n + 1) (s := s ≫ pointwiseFun S.monoidal Δ[1]) (v := δ₀)
      (fun i => ?_) (fun c => ?_) (fun c i => ?_) (fun k => ?_) ?_)
    (Edge.CompStruct.mk y rfl rfl hy₁)
  · rw [ev i eε]
    exact (proj_familyEnd i _).trans hε
  · fin_cases c
    · exact (congrArg _ (fam v₀)).trans ((proj_shapeEdge R).trans (congrArg _ pR))
    · exact (congrArg _ (fam v₁)).trans ((proj_shapeEdge B).trans (congrArg _ pB))
  · fin_cases c
    · exact (ev i eψ).symm ▸ ⟨(proj_familyEnd i _).trans hψp, hψ i⟩
    · exact (ev i eφ).symm ▸ ⟨(proj_familyEnd i _).trans hφ, hφc i⟩
  · induction k using Fin.lastCases with
    | last =>
      refine Or.inl fun i => ?_
      rw [ev i eε]
      exact isInvertibleEntry_last t hχ hl hlc el i
    | cast k =>
      obtain ⟨K⟩ := K k
      refine Or.inr ⟨fun c => ?_, fun i => ?_⟩
      · fin_cases c
        · exact (fam v₀).symm ▸ K.isInvertibleEntry_source t hχ hε ho
        · exact (fam v₁).symm ▸ K.isInvertibleEntry
      · rw [ev i eε]
        exact (K.exists_hasAdjointAt t hχ hε ho i).1
  · refine Eq.trans ?_ (congrArg ((pointwiseFun S.monoidal Δ[1]).app _) eδ).symm
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app
      (underlyingFamilies_comp_pointwiseFun S.monoidal Δ[1]) (op ⦋1⦌)) δ₀.edge).symm.trans
        (congrArg ((pointwiseFun S.monoidal Δ[1]).app _) ?_)
    exact (δ_naturality_apply J 0 y).trans ((congrArg _ hy).trans w.d₀)

/-- The same for an arrow that starts at an object that is written differently. -/
theorem isAdjointableArrow_of_edge (F : PresheafFunctor S.proj S.toPrL)
    (hq' : IsCoCartesianFibration (opFunctor.map S.objectsProj))
    {a b : ((ihom (Δ[1] : SSet.{1})).obj (underlying S.proj : SSet.{1})) _⦋0⦌} {v : Edge a b}
    {L B : S.families.total _⦋0⦌} {e : Edge L B}
    {φ : Edge B ((underlyingFamilies S.monoidal Δ[1]).app _ b)}
    {v' : Edge L ((underlyingFamilies S.monoidal Δ[1]).app _ b)}
    (hv' : v'.edge = (underlyingFamilies S.monoidal Δ[1]).app _ v.edge)
    (hv : HomotopyCategory.homMk v'.toTruncated =
      HomotopyCategory.homMk e.toTruncated ≫ HomotopyCategory.homMk φ.toTruncated)
    (hφ : S.families.proj.app _ φ.edge = (NFin.fold (n + 1)).edge)
    (hφc : S.IsPointwiseCoCartesian φ.edge) {l : Edge B L}
    (hl : S.families.proj.app _ l.edge = (NFin.rho (n + 1) (Fin.last n)).edge)
    (hlc : S.IsPointwiseCoCartesian l.edge)
    (el : HomotopyCategory.homMk e.toTruncated ≫ HomotopyCategory.homMk l.toTruncated = 𝟙 _)
    {o : CatInftyTimes.{0} _⦋0⦌} (ho : CatInftyTimes.proj.app _ o = NFin.pt 0)
    {u : Edge L ((pointwiseConstMap S.monoidal Δ[1]).app _ (F.functor.app _ o))}
    (K : ∀ k : Fin n, Nonempty (S.SmallLetter F e u k.castSucc)) :
    IsAdjointableArrow S.objectsProj v := by
  obtain rfl : (underlyingFamilies S.monoidal Δ[1]).app _ a = L := by
    rw [← v'.src_eq, hv', ← δ_naturality_apply, v.src_eq]
  obtain rfl : v' = v.map (underlyingFamilies S.monoidal Δ[1]) := Edge.ext hv'
  exact isAdjointableArrow_insertion F hq' hv hφ hφc hl hlc el ho K

end Supplements.PrLModel

end
