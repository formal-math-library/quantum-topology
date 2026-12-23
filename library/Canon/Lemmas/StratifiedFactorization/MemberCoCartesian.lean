/-
CoCartesian edges that keep one member of a family of objects over singular manifolds.
-/
import Canon.Lemmas.InfinityCat.CoCartesianQuasicategoryBase
import Canon.Lemmas.StratifiedFactorization.MemberTransformation
import Canon.Lemmas.Topology.Conical.FamilyThreads

/-!
# The edges to the members are coCartesian

Let an edge of families of objects of `E` keep one member of its source and let its target have
no other member.  A horn at its source with this initial edge has one marking that is not seen on
the horn at most, so it extends as soon as the lifts of markings of the edge are coCartesian in
`E`.  The edges to the members have degenerate lifts.

## Main results

* `BManifold.isCoCartesianEdge_toBase`
* `BManifold.isCoCartesianEdge_familyTransformation`
-/

open CategoryTheory Opposite Simplicial SimplicialCategory SSet Topology InfinityCat Topology.SnglrFam
open MonoidalCategory CartesianMonoidalCategory

noncomputable section

namespace BManifold

variable {E : SSet.{1}} {f : E ⟶ snglrNerve}

/-- An edge of families that keeps one member and has no other at its target is coCartesian over
families of singular manifolds when its lifts are coCartesian. -/
theorem isCoCartesianEdge_toBase
    (e : (alongMembers snglrMarkedNerve.forget snglrMarkedNerve.member f) _⦋1⦌)
    (i : Fin (e.base.obj ⟨⟨0⟩⟩).card) (hcard : (e.base.obj ⟨⟨1⟩⟩).card = 1)
    (hindex : ∀ j l, indexMap e.base (a := ⟨0⟩) (b := ⟨1⟩) (Fin.zero_le _) j = some l ↔ j = i)
    (hlift : ∀ (S : snglrMarkedNerve _⦋1⦌)
      (h : snglrMarkedNerve.forget.app _ S = snglrTensorNerve.map (𝟙 _) e.base),
      IsCoCartesianEdge f (e.lift (𝟙 _) S h)) :
    IsCoCartesianEdge (alongMembers.toBase snglrMarkedNerve.forget snglrMarkedNerve.member f)
      e := by
  intro n σ₀ τ hσ₀ he₀
  let t : snglrTensorNerve _⦋n + 2⦌ := yonedaEquiv τ
  let θ₁ : op ⦋n + 2⦌ ⟶ op ⦋1⦌ :=
    (stdSimplex.objEquiv (hornInitialEdge.{1} n).1).op
  have hbase : ∀ {k : SimplexCategoryᵒᵖ} (u : (Λ[n + 2, 0] : SSet.{1}).obj k),
      (σ₀.app k u).base = snglrTensorNerve.map (stdSimplex.objEquiv u.1).op t := fun u => by
    refine (ConcreteCategory.congr_hom (congr_app hσ₀ _) u).trans ?_
    show τ.app _ u.1 = _
    conv_lhs => rw [← yonedaEquiv.symm_apply_apply τ]
    rfl
  have he : e.base = snglrTensorNerve.map θ₁ t :=
    (congrArg Members.base he₀.symm).trans (hbase (hornInitialEdge n))
  have hkeep : ∃ i', KeepsOne t i' := by
    have key : ∀ (s : snglrTensorNerve _⦋1⦌), e.base = s → ∃ i' : Fin (s.obj ⟨⟨0⟩⟩).card,
        (s.obj ⟨⟨1⟩⟩).card = 1 ∧
          ∀ j l, indexMap s (a := ⟨0⟩) (b := ⟨1⟩) (Fin.zero_le _) j = some l ↔ j = i' := by
      rintro s rfl
      exact ⟨i, hcard, hindex⟩
    obtain ⟨i', h1, h2⟩ := key _ he
    refine ⟨i', ⟨h1, fun j l => ?_⟩⟩
    refine Iff.trans (Iff.of_eq (congrArg (· = some l) ?_)) (h2 j l)
    let w := CoherentNerve.Chains.edge (J := ULift.{0} (Fin 2)) ⟨0⟩ ⟨1⟩ (Fin.zero_le _) (op ⦋0⦌)
    refine Eq.trans ?_ (congrFun (index_eq_indexMap (σ := snglrTensorNerve.map θ₁ t)
      (a := ⟨0⟩) (b := ⟨1⟩) (Fin.zero_le _) _ w) j)
    exact (congrFun (index_eq_indexMap (σ := t) (a := ⟨0⟩) (b := ⟨1⟩) (Fin.zero_le _) _
      (CoherentNerve.Chains.push θ₁.unop.toOrderHom.uliftMap w)) j).symm
  obtain ⟨i', hk⟩ := hkeep
  -- the horn of a marking of the whole simplex
  let g₀ : ∀ T : {T : snglrMarkedNerve _⦋n + 2⦌ // snglrMarkedNerve.forget.app _ T = t},
      (Λ[n + 2, 0] : SSet.{1}) ⟶ E := fun T =>
    { app := fun k => TypeCat.ofHom fun u => (σ₀.app k u).lift (𝟙 k)
        (snglrMarkedNerve.map (stdSimplex.objEquiv u.1).op T.1)
        ((NatTrans.naturality_apply snglrMarkedNerve.forget _ _).trans
          ((congrArg _ T.2).trans ((hbase u).symm.trans (σ₀.app k u).map_id_base.symm)))
      naturality := fun k k' η => by
        refine ConcreteCategory.hom_ext _ _ fun u => ?_
        show Members.lift (σ₀.app k' ((Λ[n + 2, 0] : SSet.{1}).map η u)) (𝟙 k')
            (snglrMarkedNerve.map ((stdSimplex.objEquiv u.1).op ≫ η) T.1) _ =
          E.map η (Members.lift (σ₀.app k u) (𝟙 k) _ _)
        have hn := NatTrans.naturality_apply σ₀ η u
        have hm : snglrMarkedNerve.forget.app k'
            (snglrMarkedNerve.map η (snglrMarkedNerve.map (stdSimplex.objEquiv u.1).op T.1)) =
              snglrTensorNerve.map (𝟙 k ≫ η) (σ₀.app k u).base :=
          (NatTrans.naturality_apply snglrMarkedNerve.forget _ _).trans
            ((congrArg _ ((NatTrans.naturality_apply snglrMarkedNerve.forget _ _).trans
              ((congrArg _ T.2).trans (hbase u).symm))).trans (by rw [Category.id_comp]))
        refine Eq.trans ?_ ((σ₀.app k u).natural (𝟙 k) η _ _ hm)
        refine (lift_eq_of_eq hn (Functor.map_comp_apply snglrMarkedNerve _ η T.1) _
          (hm.trans ?_)).trans ?_
        · show _ = snglrTensorNerve.map (𝟙 k') (snglrTensorNerve.map η (σ₀.app k u).base)
          rw [Functor.map_id_apply, Category.id_comp]
        · show Members.lift (σ₀.app k u) (η ≫ 𝟙 k') _ _ = _
          exact Members.lift_congr _ (by rw [Category.comp_id, Category.id_comp]) _ _ _ }
  have hg₀ : ∀ T, g₀ T ≫ f = Λ[n + 2, 0].ι ≫
      yonedaEquiv.symm (snglrMarkedNerve.member.app _ T.1) := fun T => by
    refine SSet.hom_ext fun k => ConcreteCategory.hom_ext _ _ fun u => ?_
    exact ((σ₀.app k u).over _ _ _).trans
      (NatTrans.naturality_apply snglrMarkedNerve.member _ _)
  have hG : ∀ T, ∃ G : Δ[n + 2] ⟶ E,
      Λ[n + 2, 0].ι ≫ G = g₀ T ∧ G ≫ f = yonedaEquiv.symm (snglrMarkedNerve.member.app _ T.1) :=
    fun T => by
      have hS : snglrMarkedNerve.forget.app _ (snglrMarkedNerve.map θ₁ T.1) =
          snglrTensorNerve.map (𝟙 _) e.base :=
        (NatTrans.naturality_apply snglrMarkedNerve.forget _ _).trans
          ((congrArg _ T.2).trans (he.symm.trans e.map_id_base.symm))
      refine hlift _ hS n (g₀ T) _ (hg₀ T) ?_
      exact lift_eq_of_eq he₀ rfl _ _
  choose G hG₀ hG₁ using hG
  -- markings outside the horn extend to the simplex
  have hext : ∀ {k : SimplexCategoryᵒᵖ} (θ : op ⦋n + 2⦌ ⟶ k) (S : snglrMarkedNerve.obj k),
      snglrMarkedNerve.forget.app k S = snglrTensorNerve.map θ t →
      stdSimplex.objEquiv.symm θ.unop ∉ (Λ[n + 2, 0] : (Δ[n + 2] : SSet.{1}).Subcomplex).obj k →
      ∃ T : {T : snglrMarkedNerve _⦋n + 2⦌ // snglrMarkedNerve.forget.app _ T = t},
        snglrMarkedNerve.map θ T.1 = S := fun {k} θ S hS hθ => by
    obtain ⟨o, ho, h⟩ := exists_marked_extension hk θ (fun l hl => by
      by_contra hne
      exact hθ ((mem_horn_iff_notMem_range _ 0).2 ⟨l, hl, hne⟩)) S hS
    exact ⟨⟨markThread o ho, forget_markThread o ho⟩, h⟩
  have hone : ∀ T T' : {T : snglrMarkedNerve _⦋n + 2⦌ // snglrMarkedNerve.forget.app _ T = t},
      T = T' := fun ⟨T, hT⟩ ⟨T', hT'⟩ => Subtype.ext <| by
    obtain ⟨o, ho, rfl⟩ := exists_eq_markThread T hT
    obtain ⟨o', ho', rfl⟩ := exists_eq_markThread T' hT'
    obtain rfl : o = o' := hk.thread_eq ho ho'
    rfl
  classical
  let lift₁ : ∀ {k : SimplexCategoryᵒᵖ} (θ : op ⦋n + 2⦌ ⟶ k) (S : snglrMarkedNerve.obj k),
      snglrMarkedNerve.forget.app k S = snglrTensorNerve.map θ t → E.obj k := fun {k} θ S hS =>
    if hθ : stdSimplex.objEquiv.symm θ.unop ∈ (Λ[n + 2, 0] : (Δ[n + 2] : SSet.{1}).Subcomplex).obj k
    then (σ₀.app k ⟨_, hθ⟩).lift (𝟙 k) S
      (hS.trans ((hbase ⟨_, hθ⟩).trans (by rw [Equiv.apply_symm_apply]; rfl) |>.symm.trans
        (σ₀.app k ⟨_, hθ⟩).map_id_base.symm))
    else (G (hext θ S hS hθ).choose).app k (stdSimplex.objEquiv.symm θ.unop)
  have hG' : ∀ {k : SimplexCategoryᵒᵖ} (θ : op ⦋n + 2⦌ ⟶ k) (S : snglrMarkedNerve.obj k)
      (hS : snglrMarkedNerve.forget.app k S = snglrTensorNerve.map θ t) (T),
      snglrMarkedNerve.map θ (Subtype.val T) = S →
      lift₁ θ S hS = (G T).app k (stdSimplex.objEquiv.symm θ.unop) := fun {k} θ S hS T hTS => by
    simp only [lift₁]
    split_ifs with hθ
    · refine Eq.trans ?_ (ConcreteCategory.congr_hom (congr_app (hG₀ T) k) ⟨_, hθ⟩).symm
      exact lift_eq_of_eq rfl (by rw [Equiv.apply_symm_apply]; exact hTS.symm) _ _
    · rw [hone (hext θ S hS hθ).choose T]
  let z : Members snglrMarkedNerve.forget snglrMarkedNerve.member f (op ⦋n + 2⦌) :=
    ⟨t, fun k θ S hS => lift₁ θ S hS,
      fun k l θ η S hS hS' => by
        show lift₁ (θ ≫ η) _ hS' = E.map η (lift₁ θ S hS)
        by_cases hθ : stdSimplex.objEquiv.symm θ.unop ∈
            (Λ[n + 2, 0] : (Δ[n + 2] : SSet.{1}).Subcomplex).obj k
        · have he' : stdSimplex.objEquiv.symm (θ ≫ η).unop =
              (Δ[n + 2] : SSet.{1}).map η (stdSimplex.objEquiv.symm θ.unop) := rfl
          have hθη := (Λ[n + 2, 0] : (Δ[n + 2] : SSet.{1}).Subcomplex).map η hθ
          simp only [lift₁, dif_pos hθ]
          rw [dif_pos (he' ▸ hθη)]
          have hn := NatTrans.naturality_apply σ₀ η ⟨_, hθ⟩
          have hb : (σ₀.app k ⟨_, hθ⟩).base = snglrTensorNerve.map θ t :=
            (hbase ⟨_, hθ⟩).trans (by rw [Equiv.apply_symm_apply]; rfl)
          have hm : snglrMarkedNerve.forget.app l (snglrMarkedNerve.map η S) =
              snglrTensorNerve.map (𝟙 k ≫ η) (σ₀.app k ⟨_, hθ⟩).base := by
            rw [Category.id_comp, hb, ← Functor.map_comp_apply]
            exact hS'
          refine Eq.trans ?_ ((σ₀.app k ⟨_, hθ⟩).natural (𝟙 k) η _ _ hm)
          refine (lift_eq_of_eq hn rfl _ (hm.trans ?_)).trans ?_
          · show _ = snglrTensorNerve.map (𝟙 l) (snglrTensorNerve.map η (σ₀.app k ⟨_, hθ⟩).base)
            rw [Functor.map_id_apply, Category.id_comp]
          · show Members.lift (σ₀.app k ⟨_, hθ⟩) (η ≫ 𝟙 l) _ _ = _
            exact Members.lift_congr _ (by rw [Category.comp_id, Category.id_comp]) _ _ _
        · obtain ⟨T, hT⟩ := hext θ S hS hθ
          rw [hG' θ S hS T hT, hG' (θ ≫ η) _ hS' T (by rw [Functor.map_comp_apply, hT])]
          exact NatTrans.naturality_apply (G T) η (stdSimplex.objEquiv.symm θ.unop),
      fun k θ S hS => by
        show f.app k (lift₁ θ S hS) = snglrMarkedNerve.member.app k S
        by_cases hθ : stdSimplex.objEquiv.symm θ.unop ∈
            (Λ[n + 2, 0] : (Δ[n + 2] : SSet.{1}).Subcomplex).obj k
        · simp only [lift₁, dif_pos hθ]
          exact (σ₀.app k ⟨_, hθ⟩).over _ _ _
        · obtain ⟨T, hT⟩ := hext θ S hS hθ
          rw [hG' θ S hS T hT]
          refine (ConcreteCategory.congr_hom (congr_app (hG₁ T) k) _).trans ?_
          refine Eq.trans ?_ (congrArg (snglrMarkedNerve.member.app k) hT)
          exact (NatTrans.naturality_apply snglrMarkedNerve.member θ T.1).symm⟩
  refine ⟨yonedaEquiv.symm z, ?_, ?_⟩
  · refine SSet.hom_ext fun k => ConcreteCategory.hom_ext _ _ fun u => ?_
    refine Members.ext' (hbase u).symm fun l η S hS hS' => ?_
    show lift₁ ((stdSimplex.objEquiv u.1).op ≫ η) S
      (hS.trans (Functor.map_comp_apply snglrTensorNerve _ η t).symm) = _
    have hu : stdSimplex.objEquiv.symm ((stdSimplex.objEquiv u.1).op ≫ η).unop =
        (Δ[n + 2] : SSet.{1}).map η u.1 := rfl
    simp only [lift₁]
    rw [dif_pos (hu ▸ (Λ[n + 2, 0] : (Δ[n + 2] : SSet.{1}).Subcomplex).map η u.2)]
    have hn := NatTrans.naturality_apply σ₀ η u
    refine (lift_eq_of_eq hn rfl _ (hS'.trans (Functor.map_id_apply snglrTensorNerve _ _).symm)).trans ?_
    show Members.lift (σ₀.app k u) (η ≫ 𝟙 l) _ _ = _
    exact Members.lift_congr _ (Category.comp_id η) _ _ _
  · refine yonedaEquiv.injective ?_
    refine (SSet.yonedaEquiv_comp _ _).trans ?_
    exact congrArg ((alongMembers.toBase _ _ f).app _) (SSet.yonedaEquiv.apply_symm_apply
      (z : (alongMembers snglrMarkedNerve.forget snglrMarkedNerve.member f) _⦋n + 2⦌))

variable (f)

/-- The edges to the members are coCartesian. -/
theorem isCoCartesianEdge_familyTransformation [∀ X Y : SnglrFam, KanComplex (sHom X Y)]
    [Quasicategory snglrNerve] [InnerFibration f] (m : ℕ) (i : Fin m)
    (x : (fibre (familyProj f) (NFin.pt m) : SSet.{1}) _⦋0⦌) :
    IsCoCartesianEdge (familyProj f)
      (SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ familyTransformation f m i)) := by
  let k₀ : (fibre snglrTensorNerve.proj (NFin.pt.{1} m) : SSet.{1}) _⦋0⦌ :=
    (fibreBase f m).app _ x
  let g := memberHom (k₀.1.obj ⟨⟨0⟩⟩) (Fin.cast ((isOverPt_of_mem k₀.2).card ⟨0⟩).symm i)
  let e := SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ familyTransformation f m i)
  have hbase : e.base =
      (CoherentNerve.ofNerve SnglrFam).app (op ⦋1⦌) (ComposableArrows.mk₁ g) :=
    Eq.trans (show e.base = SSet.yonedaEquiv (lift (SSet.const k₀) (𝟙 Δ[1]) ≫
      memberTransformation m i) from rfl) (memberTransformation_component m i k₀)
  have hedge : ∃ i₀ : Fin (e.base.obj ⟨⟨0⟩⟩).card, (e.base.obj ⟨⟨1⟩⟩).card = 1 ∧
      ∀ j l, indexMap e.base (a := ⟨0⟩) (b := ⟨1⟩) (Fin.zero_le _) j = some l ↔ j = i₀ := by
    rw [hbase]
    refine ⟨Fin.cast ((isOverPt_of_mem k₀.2).card ⟨0⟩).symm i, rfl, fun j l => ?_⟩
    let X := (CoherentNerve.ofNerve SnglrFam).app (op ⦋1⦌) (ComposableArrows.mk₁ g)
    let w := CoherentNerve.Chains.edge (J := ULift.{0} (Fin 2)) ⟨0⟩ ⟨1⟩ (Fin.zero_le _) (op ⦋0⦌)
    rw [← congrFun (index_eq_indexMap (σ := X) (a := ⟨0⟩) (b := ⟨1⟩) (Fin.zero_le _) _ w) j]
    change HomSimplex.index g j = some l ↔ _
    constructor
    · exact fun h => Option.some_injective _ (eq_of_memberIndex_eq_some _ _ h)
    · rintro rfl
      exact (memberIndex_self _ _).trans (congrArg some (Subsingleton.elim (α := Fin 1) _ _))
  obtain ⟨i₀, hcard, hindex⟩ := hedge
  have hq : IsCoCartesianEdge (alongMembers.toBase _ _ f) e := by
    refine isCoCartesianEdge_toBase e i₀ hcard hindex fun S h => ?_
    let y : Members snglrMarkedNerve.forget snglrMarkedNerve.member f (op ⦋0⦌) := x.1
    have hy : IsOverPt m y.base := isOverPt_base f x.2
    let σd : op ⦋0⦌ ⟶ op ⦋1⦌ := (SimplexCategory.σ (0 : Fin 1)).op
    have key : ∀ (θ : op ⦋0⦌ ⟶ op ⦋1⦌) (T : snglrMarkedNerve _⦋1⦌)
        (hT : snglrMarkedNerve.forget.app _ T = snglrTensorNerve.map θ y.base),
        IsCoCartesianEdge f (y.lift θ T hT) := by
      intro θ T hT
      obtain ⟨j, hj, -⟩ := existsUnique_markAt (isOverPt_map hy θ) T hT
      subst hj
      have h0 : snglrMarkedNerve.forget.app _ (markAt hy j) = snglrTensorNerve.map (𝟙 _) y.base :=
        (forget_markAt _ _).trans y.map_id_base.symm
      have h1 : snglrMarkedNerve.map θ (markAt hy j) = markAt (isOverPt_map hy θ) j :=
        map_markAt θ hy _ j
      have h2 : snglrMarkedNerve.forget.app _ (snglrMarkedNerve.map θ (markAt hy j)) =
          snglrTensorNerve.map (𝟙 _ ≫ θ) y.base := by
        rw [Category.id_comp, h1, forget_markAt]
      have := y.natural (𝟙 _) θ (markAt hy j) h0 h2
      rw [show y.lift θ (markAt (isOverPt_map hy θ) j) hT =
        E.map θ (y.lift (𝟙 _) (markAt hy j) h0) from
          ((Members.lift_congr _ (Category.id_comp θ).symm _ _
            ((congrArg _ h1.symm).trans h2)).trans (lift_eq_of_eq rfl h1.symm _ h2)).trans this]
      obtain rfl : θ = σd := Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext _ _)
      exact isCoCartesianEdge_σ inferInstance _
    exact key _ _ _
  have hp : IsCoCartesianEdge snglrTensorNerve.proj e.base :=
    isCoCartesianEdge_memberTransformation_component m i k₀
  intro n σ₀ τ hσ₀ he₀
  obtain ⟨τ', h₁, h₂⟩ := hp n (σ₀ ≫ alongMembers.toBase _ _ f) τ
    (by rw [Category.assoc, ← hσ₀]) (congrArg Members.base he₀)
  obtain ⟨σ, h₃, h₄⟩ := hq n σ₀ τ' h₁.symm he₀
  exact ⟨σ, h₃, by rw [← Category.assoc, h₄, h₂]⟩

end BManifold

end
