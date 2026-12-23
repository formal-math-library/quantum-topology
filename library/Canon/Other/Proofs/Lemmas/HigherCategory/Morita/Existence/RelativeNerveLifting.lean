import Canon.Other.Proofs.Lemmas.HigherCategory.NerveSection.RelativeNerve
import Mathlib.AlgebraicTopology.SimplicialSet.CategoryWithFibrations

/-!
# Lifting along maps of relative nerves

A map of diagrams lifting at every object against a subcomplex of a simplex with all proper
initial segments lifts against it as a map of relative nerves: the subcomplex determines all
components but the last one, which is lifted in the value at the last object. So levelwise trivial
fibrations give trivial fibrations of relative nerves.
-/

open CategoryTheory Simplicial Opposite SSet.modelCategoryQuillen

universe u

namespace Canon.RelativeNerve

variable {C : Type} [SmallCategory C] {F G : C ⥤ SSet.{u}} (α : F ⟶ G) {n : ℕ}
  {A : (Δ[n] : SSet.{u}).Subcomplex} (v : Simplex G n) (f : (A : SSet.{u}) ⟶ relativeNerve F)

/-- The monotone map of a simplex of a standard simplex. -/
abbrev vertexMap {m : SimplexCategoryᵒᵖ} (w : (A : SSet.{u}).obj m) :
    m.unop ⟶ (⦋n⦌ : SimplexCategory) :=
  SSet.stdSimplex.objEquiv w.1

variable (hf : ∀ {m} (w : (A : SSet.{u}).obj m),
  (mapNat α).app m (f.app m w) = v.pull (vertexMap w))

include hf

/-- The simplices of a map over the subcomplex lie over the faces of the chain. -/
theorem base_eq_of_lifting {m : SimplexCategoryᵒᵖ} (w : (A : SSet.{u}).obj m) :
    (f.app m w).base = v.base.whiskerLeft (vertexMap w).toOrderHom.monotone.functor :=
  congrArg Simplex.base (hf w)

/-- The last component of a simplex over the subcomplex. -/
def partialValue {m : SimplexCategoryᵒᵖ} (w : (A : SSet.{u}).obj m) :
    (F.obj (v.base.obj ((vertexMap w).toOrderHom (Fin.last m.unop.len)))).obj m :=
  lastValue (f.app m w) (Functor.congr_obj (base_eq_of_lifting α v f hf w) _)

/-- The last components are compatible with restriction. -/
theorem map_partialValue {m m' : SimplexCategoryᵒᵖ} (g : m ⟶ m')
    (w : (A : SSet.{u}).obj m)
    (φ : v.base.obj ((vertexMap ((A : SSet.{u}).map g w)).toOrderHom (Fin.last m'.unop.len)) ⟶
      v.base.obj ((vertexMap w).toOrderHom (Fin.last m.unop.len)))
    (hφ : ∃ h, φ = v.base.map (homOfLE h)) :
    (F.map φ).app _ (partialValue α v f hf ((A : SSet.{u}).map g w)) =
      (F.obj _).map g (partialValue α v f hf w) := by
  obtain ⟨h, rfl⟩ := hφ
  have e : f.app m' ((A : SSet.{u}).map g w) = (f.app m w).pull g.unop :=
    NatTrans.naturality_apply f g w
  have hc := (congrArg (fun t : Simplex F _ ↦ t.base.obj (Fin.last m'.unop.len)) e).symm.trans
    (Functor.congr_obj (base_eq_of_lifting α v f hf ((A : SSet.{u}).map g w))
      (Fin.last m'.unop.len))
  refine (congrArg ((F.map (v.base.map (homOfLE h))).app m')
    (lastValue_congr e _ hc)).trans ?_
  refine map_lastValue_pull g.unop (f.app m w) (base_eq_of_lifting α v f hf w) hc _ ?_
  have hv : (vertexMap ((A : SSet.{u}).map g w)).toOrderHom (Fin.last m'.unop.len) =
      (vertexMap w).toOrderHom (g.unop.toOrderHom (Fin.last m'.unop.len)) := rfl
  exact (congrArg v.base.map (Subsingleton.elim (homOfLE h) (eqToHom hv ≫
    homOfLE ((vertexMap w).toOrderHom.monotone (Fin.le_last _))))).trans
      ((v.base.map_comp _ _).trans (congrArg (· ≫ _) (eqToHom_map v.base hv)))

/-- The last components, pushed forward to the last object, form a map on the subcomplex. -/
def partialMap : (A : SSet.{u}) ⟶ F.obj (v.base.obj (Fin.last n)) where
  app m := ↾fun w ↦ (F.map (v.base.map (homOfLE (Fin.le_last _)))).app m (partialValue α v f hf w)
  naturality m m' g := ConcreteCategory.hom_ext _ _ fun w ↦ by
    refine Eq.trans ?_ (NatTrans.naturality_apply (F.map _) g _)
    refine Eq.trans ?_ (congrArg ((F.map _).app m')
      (map_partialValue α v f hf g w _ ⟨?_, rfl⟩))
    · refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app (F.map_comp _ _) _) _)
      rw [← v.base.map_comp]
      rfl
    · exact (vertexMap w).toOrderHom.monotone (Fin.le_last _)

/-- The components of a map over the subcomplex lie over those of the simplex. -/
theorem app_partialValue {m : SimplexCategoryᵒᵖ} (w : (A : SSet.{u}).obj m) :
    (α.app _).app m (partialValue α v f hf w) =
      (G.obj _).map (initialRestrict (vertexMap w) (Fin.last m.unop.len)).op
        (v.fibre ((vertexMap w).toOrderHom (Fin.last m.unop.len))) := by
  refine Eq.trans (?_ : _ = lastValue ((mapNat α).app m (f.app m w))
    (Functor.congr_obj (base_eq_of_lifting α v f hf w) _)) ?_
  · exact ConcreteCategory.congr_hom (NatTrans.congr_app (α.naturality _) _) _
  · refine (lastValue_congr (hf w) _ rfl).trans ?_
    simp only [lastValue, eqToHom_refl, CategoryTheory.Functor.map_id]
    rfl

/-- The last components lie over the simplex. -/
theorem partialMap_comp_app : partialMap α v f hf ≫ α.app _ =
    A.ι ≫ SSet.yonedaEquiv.symm (v.fibre (Fin.last n)) := by
  refine NatTrans.ext (funext fun m ↦ ConcreteCategory.hom_ext _ _ fun w ↦ ?_)
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app (α.naturality _) _) _).trans ?_
  refine (congrArg ((G.map _).app m) (app_partialValue α v f hf w)).trans ?_
  refine (NatTrans.naturality_apply (G.map _) _ _).trans ?_
  refine (congrArg ((G.obj _).map _) (v.compat _ _ (Fin.le_last _))).trans ?_
  refine ((G.obj _).map_comp_apply _ _ _).symm.trans ?_
  have hw : w.1 = SSet.stdSimplex.objEquiv.symm (vertexMap w) :=
    (Equiv.symm_apply_apply _ _).symm
  show _ = (SSet.yonedaEquiv.symm (v.fibre (Fin.last n))).app m w.1
  rw [hw, SSet.yonedaEquiv_symm_app_objEquiv_symm]
  exact congrArg (fun k ↦ (G.obj _).map k _) (Quiver.Hom.unop_inj
    (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ rfl)))

omit hf

/-- A square against a map of relative nerves has a lift when its square in the values at the last
object has one. -/
theorem exists_lift_mapNat
    (hA : ∀ j : Fin n, SSet.stdSimplex.objEquiv.symm (initialSegment j.castSucc) ∈
      A.obj (op ⦋(j : ℕ)⦌))
    (hf : ∀ {m} (w : (A : SSet.{u}).obj m),
      (mapNat α).app m (f.app m w) = v.pull (vertexMap w))
    {l : (Δ[n] : SSet.{u}) ⟶ F.obj (v.base.obj (Fin.last n))}
    (hl₀ : A.ι ≫ l = partialMap α v f hf)
    (hl₁ : l ≫ α.app _ = SSet.yonedaEquiv.symm (v.fibre (Fin.last n))) :
    ∃ z : (Δ[n] : SSet.{u}) ⟶ relativeNerve F,
      A.ι ≫ z = f ∧ z ≫ mapNat α = SSet.yonedaEquiv.symm (show (relativeNerve G) _⦋n⦌ from v) := by
  let z := SSet.yonedaEquiv l
  let seg (j : Fin n) : (A : SSet.{u}).obj (op ⦋(j : ℕ)⦌) :=
    ⟨_, hA j⟩
  let val (j : Fin n) : (F.obj (v.base.obj j.castSucc)).obj (op ⦋(j : ℕ)⦌) :=
    partialValue α v f hf (seg j)
  have hlast : ∀ {m} (w : (A : SSet.{u}).obj m),
      (F.map (v.base.map (homOfLE (Fin.le_last _)))).app m (partialValue α v f hf w) =
        (F.obj _).map (vertexMap w).op z := fun {m} w ↦ by
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app hl₀ m) w).symm.trans ?_
    show l.app m w.1 = _
    rw [← SSet.yonedaEquiv_symm_app_objEquiv_symm]
    simp [z]
  let fib : ∀ j : Fin (n + 1), (F.obj (v.base.obj j)).obj (op ⦋(j : ℕ)⦌) :=
    Fin.lastCases z val
  have hseg : ∀ {i : Fin n}, fib i.castSucc = val i := fun {i} ↦ Fin.lastCases_castSucc ..
  have hz : fib (Fin.last n) = z := Fin.lastCases_last ..
  have hfib : ∀ {m} (w : (A : SSet.{u}).obj m) (k : Fin (n + 1))
      (h : (vertexMap w).toOrderHom (Fin.last m.unop.len) ≤ k) (r : m.unop ⟶ ⦋(k : ℕ)⦌),
      r ≫ initialSegment k = vertexMap w →
      (F.map (v.base.map (homOfLE h))).app m (partialValue α v f hf w) =
        (F.obj _).map r.op (fib k) := by
    intro m w k h r hr
    induction k using Fin.lastCases with
    | last =>
      obtain rfl : r = vertexMap w := (Category.comp_id r).symm.trans hr
      rw [hz]
      exact hlast w
    | cast j =>
      obtain rfl : w = (A : SSet.{u}).map r.op (seg j) :=
        Subtype.ext (SSet.stdSimplex.objEquiv.injective hr.symm)
      rw [hseg]
      exact map_partialValue α v f hf r.op (seg j) _ ⟨h, rfl⟩
  let s : Simplex F n :=
    { base := v.base
      fibre := fib
      compat := fun i j hij ↦ by
        induction i using Fin.lastCases with
        | last =>
          obtain rfl : Fin.last n = j := le_antisymm hij (Fin.le_last j)
          have h₁ : v.base.map (homOfLE hij) = 𝟙 _ := v.base.map_id _
          rw [h₁, CategoryTheory.Functor.map_id]
          refine ((F.obj _).map_id_apply _ (fib (Fin.last n))).symm.trans ?_
          exact congrArg (fun k ↦ (F.obj _).map k _) (Quiver.Hom.unop_inj
            (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ rfl)))
        | cast i =>
          rw [hseg]
          exact hfib (seg i) j hij (initialIncl hij) (SimplexCategory.Hom.ext _ _
            (OrderHom.ext _ _ rfl)) }
  refine ⟨SSet.yonedaEquiv.symm (show (relativeNerve F) _⦋n⦌ from s), ?_, ?_⟩
  · refine NatTrans.ext (funext fun m ↦ ConcreteCategory.hom_ext _ _ fun w ↦ ?_)
    show (SSet.yonedaEquiv.symm (show (relativeNerve F) _⦋n⦌ from s)).app m w.1 = _
    refine (congrArg ((SSet.yonedaEquiv.symm
        (show (relativeNerve F) _⦋n⦌ from s)).app m) (show w.1 =
      SSet.stdSimplex.objEquiv.symm (vertexMap w) from (Equiv.symm_apply_apply _ _).symm)).trans ?_
    refine (SSet.yonedaEquiv_symm_app_objEquiv_symm ..).trans ?_
    refine simplex_eq_of_transport (f.app m w) (base_eq_of_lifting α v f hf w) _ (fun j ↦ ?_) _
    let w' := (A : SSet.{u}).map (initialSegment j).op w
    have hv : (vertexMap w').toOrderHom (Fin.last (j : ℕ)) = (vertexMap w).toOrderHom j := rfl
    have e : f.app _ w' = (f.app m w).pull (initialSegment j) :=
      NatTrans.naturality_apply f (initialSegment j).op w
    refine (hfib w' ((vertexMap w).toOrderHom j) hv.le (initialRestrict (vertexMap w) j)
      (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ rfl))).symm.trans ?_
    have h₁ : v.base.map (homOfLE hv.le) = eqToHom (congrArg v.base.obj hv) :=
      (congrArg v.base.map (Subsingleton.elim _ (eqToHom hv))).trans (eqToHom_map _ _)
    rw [h₁, partialValue]
    have hc := (congrArg (fun t : Simplex F _ ↦ t.base.obj (Fin.last (j : ℕ))) e).symm.trans
      (Functor.congr_obj (base_eq_of_lifting α v f hf w') (Fin.last (j : ℕ)))
    refine (congrArg ((F.map (eqToHom _)).app _) (lastValue_congr e _ hc)).trans ?_
    refine (map_eqToHom_map_eqToHom _ _ _).trans (congrArg ((F.map (eqToHom _)).app _) ?_)
    exact (F.obj _).map_id_apply _ ((f.app m w).fibre j)
  · refine SSet.yonedaEquiv.injective ((SSet.yonedaEquiv_comp _ _).trans ?_)
    refine (congrArg ((mapNat α).app _) (Equiv.apply_symm_apply _ _)).trans ?_
    rw [Equiv.apply_symm_apply]
    refine Simplex.ext (C := C) rfl (heq_of_eq (funext fun j ↦ ?_))
    show (α.app _).app _ (fib j) = v.fibre j
    induction j using Fin.lastCases with
    | last =>
      rw [hz]
      refine (ConcreteCategory.congr_hom (NatTrans.congr_app hl₁ _) _).trans ?_
      exact SSet.yonedaEquiv.apply_symm_apply _
    | cast j =>
      rw [hseg]
      refine (app_partialValue α v f hf (seg j)).trans ?_
      refine Eq.trans ?_ ((G.obj _).map_id_apply _ (v.fibre j.castSucc))
      rfl

/-- A map of diagrams lifting at every object against a subcomplex of a simplex with all proper
initial segments lifts against it as a map of relative nerves. -/
theorem hasLiftingProperty_mapNat
    (hA : ∀ j : Fin n, SSet.stdSimplex.objEquiv.symm (initialSegment j.castSucc) ∈
      A.obj (op ⦋(j : ℕ)⦌))
    (hα : ∀ c, HasLiftingProperty A.ι (α.app c)) : HasLiftingProperty A.ι (mapNat α) := by
  constructor
  intro f t sq
  let v : Simplex G n := SSet.yonedaEquiv t
  have hf : ∀ {m} (w : (A : SSet.{u}).obj m),
      (mapNat α).app m (f.app m w) = v.pull (vertexMap w) := fun {m} w ↦ by
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app sq.w m) w).trans ?_
    change t.app m w.1 = (relativeNerve G).map (vertexMap w).op (SSet.yonedaEquiv t)
    rw [← SSet.yonedaEquiv_symm_app_objEquiv_symm]
    simp
  have := hα (v.base.obj (Fin.last n))
  have sq' : CommSq (partialMap α v f hf) A.ι (α.app _)
      (SSet.yonedaEquiv.symm (v.fibre (Fin.last n))) := ⟨partialMap_comp_app α v f hf⟩
  obtain ⟨z, hz₀, hz₁⟩ := exists_lift_mapNat α v f hA hf sq'.fac_left sq'.fac_right
  exact ⟨⟨⟨z, hz₀, hz₁.trans (SSet.yonedaEquiv.symm_apply_apply t)⟩⟩⟩

/-- An initial segment short of the last vertex lies in the boundary. -/
theorem initialSegment_mem_boundary (j : Fin n) :
    SSet.stdSimplex.objEquiv.symm (initialSegment j.castSucc) ∈
      (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).obj (op ⦋(j : ℕ)⦌) := by
  rw [SSet.mem_boundary_iff_notMem_range]
  refine ⟨Fin.last n, ?_⟩
  rintro ⟨a, ha⟩
  have h : ((initialSegment j.castSucc).toOrderHom a : ℕ) = n := congrArg Fin.val ha
  have h' : (a : ℕ) < (j : ℕ) + 1 := a.2
  change (a : ℕ) = n at h
  omega

/-- A map of diagrams which is a trivial fibration at every object gives a trivial fibration of
relative nerves. -/
theorem rlp_mapNat (hα : ∀ c, (MorphismProperty.monomorphisms SSet.{u}).rlp (α.app c)) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp (mapNat α) := by
  rw [SSet.rlp_monomorphisms]
  rintro _ _ _ ⟨n⟩
  exact hasLiftingProperty_mapNat α initialSegment_mem_boundary fun c ↦
    hα c _ (inferInstanceAs (Mono _))

end Canon.RelativeNerve
