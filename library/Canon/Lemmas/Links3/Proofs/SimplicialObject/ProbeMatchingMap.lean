import Canon.Lemmas.CobordismGeneral.Models.FirstVertex.Determined
import Canon.Published3.SimplicialObject.RelativeMatchingMap

/-!
# The matching maps of probes

A contravariant functor `P` from simplicial sets to simplicial sets has a probe at every simplicial
set `K`, whose simplices of dimension `m` are the maps from `K` to `P Δ[m]`.  The probes at the
simplices form a simplicial object, and the probe at the boundary of a simplex is its matching
object.  So the comparison of the probes at a simplex and at its boundary is the official relative
matching map.

## Main results

* `Published3.Links.ProbeMatchingMap.isLimit`: the probe at a boundary is the matching object.
* `Published3.Links.ProbeMatchingMap.exists_iso`: the two relative matching maps agree.
-/

universe u

open CategoryTheory Limits Opposite Simplicial CobordismGeneral.Determined

noncomputable section

namespace Published3.Links.ProbeMatchingMap

variable {P Q : SSet.{u}ᵒᵖ ⥤ SSet.{u}} (η : P ⟶ Q) (k : ℕ)

/-- The probes of the identity. -/
theorem probeMap_id (K : SSet.{u}) : probeMap (P := P) (𝟙 K) = 𝟙 (probe P K) :=
  SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun (f : K ⟶ P.obj _) =>
    show 𝟙 K ≫ f = f from Category.id_comp f

/-- The probes of a composition. -/
theorem probeMap_comp {K L M : SSet.{u}} (i : K ⟶ L) (j : L ⟶ M) :
    probeMap (P := P) (i ≫ j) = probeMap j ≫ probeMap i :=
  SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun (f : M ⟶ P.obj _) =>
    show (i ≫ j) ≫ f = i ≫ j ≫ f from Category.assoc i j f

/-- The probes at the simplices as a simplicial object. -/
def probes (P : SSet.{u}ᵒᵖ ⥤ SSet.{u}) : SimplicialObject SSet.{u} where
  obj j := probe P (SSet.stdSimplex.obj j.unop)
  map θ := probeMap (SSet.stdSimplex.map θ.unop)
  map_id j := (congrArg probeMap (SSet.stdSimplex.map_id j.unop)).trans (probeMap_id _)
  map_comp θ θ' := (congrArg probeMap (SSet.stdSimplex.map_comp θ'.unop θ.unop)).trans
    (probeMap_comp _ _)

/-- A natural transformation gives a map of the simplicial objects of probes. -/
def probesMap : probes P ⟶ probes Q where
  app j := probeApp η (SSet.stdSimplex.obj j.unop)

variable {k}

/-- A simplex of the boundary as a map of simplicial sets. -/
def face {j : SimplexCategoryᵒᵖ} (σ : (∂Δ[k] : SSet.{0}).obj j) :
    SSet.stdSimplex.obj j.unop ⟶ (∂Δ[k] : SSet.{u}) :=
  SSet.yonedaEquiv.symm ⟨SSet.stdSimplex.objEquiv.symm (SSet.stdSimplex.objEquiv σ.1), σ.2⟩

/-- The maps of the simplices are compatible with the operators of the boundary. -/
theorem map_face {i j : SimplexCategoryᵒᵖ} (σ : (∂Δ[k] : SSet.{0}).obj i) (θ : i ⟶ j) :
    SSet.stdSimplex.map θ.unop ≫ face.{u} σ = face ((∂Δ[k] : SSet.{0}).map θ σ) :=
  SSet.yonedaEquiv_symm_naturality_left θ.unop _

/-- The maps of the simplices into the whole simplex. -/
theorem face_ι {j : SimplexCategoryᵒᵖ} (σ : (∂Δ[k] : SSet.{0}).obj j) :
    face.{u} σ ≫ ∂Δ[k].ι = SSet.stdSimplex.map (SSet.stdSimplex.objEquiv σ.1) :=
  SSet.yonedaEquiv_symm_comp _ _

/-- The probe at the boundary as a cone over the probes at its simplices. -/
def cone (P : SSet.{u}ᵒᵖ ⥤ SSet.{u}) (k : ℕ) : WeightedCone (∂Δ[k] : SSet.{0}) (probes P) :=
  WeightedCone.mk (probe P (∂Δ[k] : SSet.{u})) (fun _ σ => probeMap (face σ)) fun _ _ σ θ =>
    (probeMap_comp _ _).symm.trans (congrArg probeMap (map_face σ θ))

/-- The comparison of the boundary of a simplex in two universes. -/
def lower {j : SimplexCategoryᵒᵖ} (σ : (∂Δ[k] : SSet.{u}).obj j) : (∂Δ[k] : SSet.{0}).obj j :=
  ⟨SSet.stdSimplex.objEquiv.symm (SSet.stdSimplex.objEquiv σ.1), σ.2⟩

/-- The comparison of the boundaries is compatible with the operators. -/
theorem map_lower {i j : SimplexCategoryᵒᵖ} (σ : (∂Δ[k] : SSet.{u}).obj i) (θ : i ⟶ j) :
    lower ((∂Δ[k] : SSet.{u}).map θ σ) = (∂Δ[k] : SSet.{0}).map θ (lower σ) :=
  rfl

/-- The value of a map at a simplex of the boundary. -/
theorem yonedaEquiv_face {X : SSet.{u}} (f : (∂Δ[k] : SSet.{u}) ⟶ X) {j : SimplexCategoryᵒᵖ}
    (σ : (∂Δ[k] : SSet.{u}).obj j) : SSet.yonedaEquiv (face (lower σ) ≫ f) = f.app j σ :=
  (SSet.yonedaEquiv_comp _ _).trans (congrArg (f.app j) (SSet.yonedaEquiv.apply_symm_apply _))

/-- A map into the probe at the boundary is determined by its restrictions. -/
theorem hom_ext {T : SSet.{u}} {a b : T ⟶ probe P (∂Δ[k] : SSet.{u})}
    (h : ∀ {j : SimplexCategoryᵒᵖ} (σ : (∂Δ[k] : SSet.{0}).obj j),
      a ≫ probeMap (face σ) = b ≫ probeMap (face σ)) : a = b := by
  refine SSet.hom_ext fun l => ConcreteCategory.hom_ext _ _ fun t => ?_
  refine SSet.hom_ext fun j => ConcreteCategory.hom_ext _ _ fun σ => ?_
  refine (yonedaEquiv_face _ σ).symm.trans (Eq.trans ?_ (yonedaEquiv_face _ σ))
  exact congrArg SSet.yonedaEquiv
    (ConcreteCategory.congr_hom (NatTrans.congr_app (h (lower σ)) l) t)

section Lift

variable (s : WeightedCone (∂Δ[k] : SSet.{0}) (probes P)) {i j l l' : SimplexCategoryᵒᵖ}
  (t : s.pt.obj l) (σ : (∂Δ[k] : SSet.{0}).obj i)

/-- The map that a cone over the probes gives at a simplex of the boundary. -/
def value : SSet.stdSimplex.obj i.unop ⟶ P.obj (op (SSet.stdSimplex.obj l.unop)) :=
  (WeightedCone.π s σ).app l t

/-- The maps of a cone are compatible with the operators of the boundary. -/
theorem map_value (θ : i ⟶ j) :
    SSet.stdSimplex.map θ.unop ≫ value s t σ = value s t ((∂Δ[k] : SSet.{0}).map θ σ) :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (WeightedCone.w s σ θ) l) t

/-- The maps of a cone are compatible with the operators of its point. -/
theorem value_map (a : l ⟶ l') :
    value s (s.pt.map a t) σ = value s t σ ≫ P.map (SSet.stdSimplex.map a.unop).op :=
  NatTrans.naturality_apply (WeightedCone.π s σ) a t

/-- The map into the probe at the boundary with given restrictions. -/
def lift : s.pt ⟶ probe P (∂Δ[k] : SSet.{u}) where
  app l := ↾fun t =>
    { app := fun j => ↾fun σ => SSet.yonedaEquiv (value s t (lower σ))
      naturality := fun i j θ => ConcreteCategory.hom_ext _ _ fun σ => by
        change SSet.yonedaEquiv (value s t (lower ((∂Δ[k] : SSet.{u}).map θ σ))) =
          (P.obj (op (SSet.stdSimplex.obj l.unop))).map θ (SSet.yonedaEquiv (value s t (lower σ)))
        rw [map_lower, ← map_value, ← SSet.yonedaEquiv_naturality]
        rfl }
  naturality l l' a := ConcreteCategory.hom_ext _ _ fun t =>
    SSet.hom_ext fun j => ConcreteCategory.hom_ext _ _ fun σ =>
      (congrArg SSet.yonedaEquiv (value_map s t (lower σ) a)).trans (SSet.yonedaEquiv_comp _ _)

/-- The restrictions of the map into the probe at the boundary. -/
theorem lift_probeMap : lift s ≫ probeMap (face σ) = WeightedCone.π s σ := by
  have h : lower.{u} (SSet.yonedaEquiv (face σ)) = σ :=
    congrArg lower (SSet.yonedaEquiv.apply_symm_apply _)
  refine SSet.hom_ext fun l => ConcreteCategory.hom_ext _ _ fun t => SSet.yonedaEquiv.injective ?_
  exact congrArg (fun σ => SSet.yonedaEquiv (value s t σ)) h

end Lift

/-- **The probe at the boundary of a simplex is the matching object** of the probes. -/
def isLimit (P : SSet.{u}ᵒᵖ ⥤ SSet.{u}) (k : ℕ) : (cone P k).IsLimit where
  lift s := lift s
  fac s σ := lift_probeMap s σ.snd
  uniq s _ hm := hom_ext fun σ =>
    (hm (Functor.elementsMk _ _ σ)).trans (lift_probeMap s σ).symm

/-- The identification of the probe at the boundary with the matching object. -/
def boundaryIso (P : SSet.{u}ᵒᵖ ⥤ SSet.{u}) (k : ℕ) :
    probe P (∂Δ[k] : SSet.{u}) ≅ (probes P).matchingObject k :=
  (isLimit P k).conePointUniqueUpToIso (Functor.isLimitWeightedLimCone (∂Δ[k] : SSet.{0}) _)

/-- The components of the identification are the restrictions. -/
theorem boundaryIso_hom_π {j : SimplexCategoryᵒᵖ} (σ : (∂Δ[k] : SSet.{0}).obj j) :
    (boundaryIso P k).hom ≫ Functor.weightedLimObjObjπ (∂Δ[k] : SSet.{0}) _ σ =
      probeMap (face σ) :=
  IsLimit.conePointUniqueUpToIso_hom_comp (isLimit P k)
    (Functor.isLimitWeightedLimCone (∂Δ[k] : SSet.{0}) _) (Functor.elementsMk _ _ σ)

variable (P k) in
/-- Restriction to the boundary is the matching map of the probes. -/
theorem probeMap_boundaryIso :
    probeMap ∂Δ[k].ι ≫ (boundaryIso P k).hom = (probes P).matchingMap k :=
  Functor.weightedLimObjObj.hom_ext fun σ =>
    (Category.assoc _ _ _).trans <| (congrArg (_ ≫ ·) (boundaryIso_hom_π σ)).trans <|
      (probeMap_comp _ _).symm.trans <| (congrArg probeMap (face_ι σ)).trans
        (matchingMap_π (X := probes P) σ).symm

variable (k) in
/-- A natural transformation induces the same map of the matching objects. -/
theorem probeApp_boundaryIso : probeApp η (∂Δ[k] : SSet.{u}) ≫ (boundaryIso Q k).hom =
    (boundaryIso P k).hom ≫ Functor.weightedLimObjMap (∂Δ[k] : SSet.{0}) (probesMap η) :=
  Functor.weightedLimObjObj.hom_ext fun σ => by
    rw [Category.assoc, boundaryIso_hom_π, Category.assoc, Functor.weightedLimObjMap_π,
      ← Category.assoc, boundaryIso_hom_π]
    rfl

variable (k) in
/-- **The comparison of the probes at a simplex and at its boundary is the relative matching map**
of the simplicial objects of probes. -/
theorem exists_iso : ∃ e : matching η k ≅
    pullback (Functor.weightedLimObjMap (∂Δ[k] : SSet.{0}) (probesMap η))
      ((probes Q).matchingMap k),
    e.hom ≫ pullback.fst _ _ = pullback.fst _ _ ≫ (boundaryIso P k).hom ∧
      e.hom ≫ pullback.snd _ _ = pullback.snd _ _ ∧
      matchingMap η k ≫ e.hom = relativeMatchingMap k (probesMap η) := by
  let e : matching η k ≅ pullback (Functor.weightedLimObjMap (∂Δ[k] : SSet.{0}) (probesMap η))
      ((probes Q).matchingMap k) :=
    let i : probe Q Δ[k] ≅ (probes Q).obj (op ⦋k⦌) := Iso.refl _
    asIso (pullback.map _ _ _ _ (boundaryIso P k).hom i.hom (boundaryIso Q k).hom
      (probeApp_boundaryIso η k) ((probeMap_boundaryIso Q k).trans (Category.id_comp _).symm))
  have h₁ : e.hom ≫ pullback.fst _ _ = pullback.fst _ _ ≫ (boundaryIso P k).hom :=
    pullback.lift_fst _ _ _
  have h₂ : e.hom ≫ pullback.snd _ _ = pullback.snd _ _ :=
    (pullback.lift_snd _ _ _).trans (Category.comp_id _)
  refine ⟨e, h₁, h₂, pullback.hom_ext ?_ ?_⟩
  · rw [Category.assoc, h₁, ← Category.assoc, matchingMap_fst, probeMap_boundaryIso]
    exact (pullback.lift_fst _ _ _).symm
  · rw [Category.assoc, h₂]
    exact (matchingMap_snd η k).trans (pullback.lift_snd _ _ _).symm

end Published3.Links.ProbeMatchingMap
