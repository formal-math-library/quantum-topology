/-
Vertices of families of singular manifolds.
-/
import Canon.Topology.Stratified.Conical.Families
import Canon.Lemmas.InfinityCat.OfOrderFunctorComp
import Canon.Lemmas.Topology.Conical.NerveEdge

/-!
# Vertices of families of singular manifolds

The objects of the coherent nerves of families, plain and with a chosen member: each is that of
one family, and the simplices with a chosen member over a degenerate one are the degenerate ones,
one for each member.
-/

noncomputable section

namespace Topology.SnglrFam

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite Simplicial SSet InfinityCat
open Topology.ConicalLevel

/-- The chosen member commutes with the passage from the nerve to the coherent nerve. -/
theorem member_ofNerve {n : SimplexCategoryᵒᵖ} (S : (nerve SnglrFamPt).obj n) :
    snglrMarkedNerve.member.app n ((CoherentNerve.ofNerve SnglrFamPt).app n S) =
      (CoherentNerve.ofNerve SnglrInfty).app n
        ((nerveMap (CoherentNerve.underlying SnglrFamPt.member)).app n S) :=
  CoherentNerve.ofOrderFunctor_comp_enriched _ _

/-- Forgetting the member commutes with the passage from the nerve to the coherent nerve. -/
theorem forget_ofNerve {n : SimplexCategoryᵒᵖ} (S : (nerve SnglrFamPt).obj n) :
    snglrMarkedNerve.forget.app n ((CoherentNerve.ofNerve SnglrFamPt).app n S) =
      (CoherentNerve.ofNerve SnglrFam).app n
        ((nerveMap (CoherentNerve.underlying SnglrFamPt.forget)).app n S) :=
  CoherentNerve.ofOrderFunctor_comp_enriched _ _

/-! ### Vertices and edges of coherent nerves of families -/

/-- A vertex of a coherent nerve is that of its object. -/
theorem eq_ofNerve_mk₀ {C : Type 1} [Category.{0} C] [SimplicialCategory C]
    (S : (SimplicialNerve C) _⦋0⦌) :
    S = (CoherentNerve.ofNerve C).app (op ⦋0⦌) (ComposableArrows.mk₀ (S.obj ⟨⟨0⟩⟩)) := by
  have : Subsingleton (Fin ((unop (op ⦋0⦌)).len + 1)) := inferInstanceAs (Subsingleton (Fin 1))
  refine EnrichedFunctor.ext _ (fun ⟨⟨i⟩⟩ => by rw [Subsingleton.elim i 0]; rfl) fun i j => ?_
  obtain ⟨⟨i⟩⟩ := i
  obtain ⟨⟨j⟩⟩ := j
  obtain rfl : i = 0 := Subsingleton.elim _ _
  obtain rfl : j = 0 := Subsingleton.elim _ _
  refine (Category.comp_id _).trans ?_
  ext d σ
  exact (CoherentNerve.map_app_eq_constSimplex S (𝟙 _)
    (fun p => SimplicialThickening.hom_ext _ _ p _ fun t => by
      obtain rfl : t = ⟨0⟩ := Subsingleton.elim _ _
      exact ⟨fun _ => by simp [SimplicialThickening.id_I],
        fun _ => SimplicialThickening.Path.left p⟩) d σ).trans
    (congrArg (CoherentNerve.constSimplex · d) ((CoherentNerve.underlying S).map_id _))

/-- The vertex of a family. -/
def famVertex (X : SnglrFam) : snglrTensorNerve _⦋0⦌ :=
  (CoherentNerve.ofNerve SnglrFam).app (op ⦋0⦌) (ComposableArrows.mk₀ X)

/-- The vertex of a family with a chosen member. -/
def ptVertex (X : SnglrFam) (i : Fin X.card) : snglrMarkedNerve _⦋0⦌ :=
  (CoherentNerve.ofNerve SnglrFamPt).app (op ⦋0⦌) (ComposableArrows.mk₀ ⟨X, i⟩)

/-- The vertex of a chosen member lies over that of its family. -/
theorem forget_ptVertex (X : SnglrFam) (i : Fin X.card) :
    snglrMarkedNerve.forget.app _ (ptVertex X i) = famVertex X :=
  (forget_ofNerve _).trans (congrArg _ (ComposableArrows.ext₀ rfl))

/-- The member of the vertex of a chosen member is the vertex of that member. -/
theorem member_ptVertex (X : SnglrFam) (i : Fin X.card) :
    snglrMarkedNerve.member.app _ (ptVertex X i) = snglrNerve.vertex (X.mem i) := by
  rw [← Topology.snglrNerve.ofNerve_mk₀]
  exact (member_ofNerve _).trans (congrArg _ (ComposableArrows.ext₀ rfl))

/-- Every vertex is that of one family. -/
theorem exists_eq_famVertex (b : snglrTensorNerve _⦋0⦌) : ∃ X, b = famVertex X :=
  ⟨_, eq_ofNerve_mk₀ b⟩

/-- Different families have different vertices. -/
theorem famVertex_injective : Function.Injective famVertex := fun _ _ h =>
  congrArg (fun S : snglrTensorNerve _⦋0⦌ => EnrichedFunctor.obj S ⟨⟨0⟩⟩) h

/-- Different members of a family have different vertices. -/
theorem ptVertex_injective (X : SnglrFam) : Function.Injective (ptVertex X) := fun i j h => by
  have h' := congrArg (fun S : snglrMarkedNerve _⦋0⦌ => EnrichedFunctor.obj S ⟨⟨0⟩⟩) h
  exact eq_of_heq (Sigma.mk.inj_iff.1 h').2

/-- A simplex of families with a chosen member is determined by the families and the choices at
the vertices. -/
theorem marked_ext {k : SimplexCategoryᵒᵖ} {S T : snglrMarkedNerve.obj k}
    (ho : ∀ v, S.obj v = T.obj v)
    (h : snglrMarkedNerve.forget.app k S = snglrMarkedNerve.forget.app k T) : S = T := by
  obtain ⟨o, m, _, _⟩ := S
  obtain ⟨o', m', _, _⟩ := T
  obtain rfl : o = o' := funext ho
  obtain rfl : m = m' := by
    have hm : (fun v w => m v w ≫ SnglrFamPt.forget.map (o v) (o w)) =
        fun v w => m' v w ≫ SnglrFamPt.forget.map (o v) (o w) :=
      eq_of_heq (congr_arg_heq (fun S : EnrichedFunctor SSet _ SnglrFam => S.map) h)
    funext v w
    refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun σ => ?_)
    refine Subtype.ext ?_
    have h' := ConcreteCategory.congr_hom (congr_app (congrFun₂ hm v w) d) σ
    exact h' 
  rfl

/-- The simplices with a chosen member over the degenerate simplex of a family are the degenerate
ones: one for each member. -/
theorem existsUnique_ptVertex (X : SnglrFam) {k : SimplexCategoryᵒᵖ} (θ : op ⦋0⦌ ⟶ k)
    (m : snglrMarkedNerve.obj k)
    (h : snglrMarkedNerve.forget.app k m = snglrTensorNerve.map θ (famVertex X)) :
    ∃! i, snglrMarkedNerve.map θ (ptVertex X i) = m := by
  obtain ⟨o, mp, _, _⟩ := m
  have hfam : ∀ v, ∃ i, o v = ⟨X, i⟩ := fun v => by
    have hv : (o v).fam = X :=
      congrArg (fun S : EnrichedFunctor SSet _ SnglrFam => S.obj v) h
    rcases hov : o v with ⟨F, i⟩
    rw [hov] at hv
    obtain rfl : F = X := hv
    exact ⟨i, rfl⟩
  choose ι hι using hfam
  obtain rfl : o = fun v => ⟨X, ι v⟩ := funext hι
  have hle : ∀ v w, v.as ≤ w.as → ι v = ι w := fun v w hvw => by
    let σ := SimplicialCategory.homEquiv' v w (CoherentNerve.edgePath v.as w.as hvw)
    let T := EnrichedFunctor SSet.{0} (SimplicialThickening (ULift.{0} (Fin (k.unop.len + 1))))
      SnglrFam
    have hT : @Eq T _ _ := h
    have hh := congr_arg_heq (fun S : T => S.map) hT
    have hm := congrFun₂ (eq_of_heq hh) v w
    have h' := congrArg SnglrFam.HomSimplex.index
      (ConcreteCategory.congr_hom (congr_app hm (op ⦋0⦌)) σ)
    have e := ((mp v w).app (op ⦋0⦌) σ).2
    exact Option.some_injective _ ((congrFun h' (ι v)).symm.trans e)
  let v₀ : SimplicialThickening (ULift.{0} (Fin (k.unop.len + 1))) := ⟨⟨0⟩⟩
  refine ⟨ι v₀, marked_ext (fun v => ?_) ?_, fun i hi => ?_⟩
  · exact congrArg (Sigma.mk X) (hle v₀ v (Fin.zero_le v.as.down))
  · exact (NatTrans.naturality_apply snglrMarkedNerve.forget θ _).trans
      ((congrArg _ (forget_ptVertex X _)).trans h.symm)
  · have h' := congrArg (fun S : snglrMarkedNerve.obj k => EnrichedFunctor.obj S v₀) hi
    exact eq_of_heq (Sigma.mk.inj_iff.1 h').2

/-- A vertex over that of a family is the vertex of one of its members. -/
theorem exists_ptVertex (X : SnglrFam) (v : snglrMarkedNerve _⦋0⦌)
    (hv : snglrMarkedNerve.forget.app _ v = famVertex X) : ∃ i, ptVertex X i = v := by
  have h : snglrTensorNerve.map (𝟙 (op ⦋0⦌)) (famVertex X) = famVertex X := by simp
  obtain ⟨i, hi, -⟩ := existsUnique_ptVertex X (𝟙 _) v (hv.trans h.symm)
  exact ⟨i, by simpa using hi⟩

end Topology.SnglrFam

end
