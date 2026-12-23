import Canon.Other.Proofs.Lemmas.HigherCategory.MappingSpace.Simplex
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.CoherentNerve.SliceFactor

/-!
# The triangle of a family of parts of a vertex

For a monotone family of arrows to a vertex of a coherent nerve, indexed by the vertices of a
simplicial set, the sources form a cylinder to the vertex, and over the mapping simplex of the
simplices of the slice landing in them there is a triangle: from a simplex through the sources to
the vertex.

## Main definitions

* `Canon.coherentNerve.partCylinder`
* `Canon.coherentNerve.triangle`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite
open CartesianMonoidalCategory (fst snd lift)

universe u

namespace Canon.coherentNerve

variable {C : Type u} [EnrichedCategory SSet.{0} C] {m m' : SimplexCategoryᵒᵖ}
  {v : (SimplicialNerve (ForgetEnrichment SSet.{0} C)).obj (op ⦋0⦌)}

/-- What factors through an arrow factors through those it factors through. -/
theorem exists_factor_trans {A B X : C} (e : A = B) {D D' : Sub A}
    (h : ∃ φ : (D.obj ⟶[SSet.{0}] D'.obj).obj (op ⦋0⦌), compAt φ D'.hom = D.hom)
    {L : SimplexCategoryᵒᵖ} {f : (X ⟶[SSet.{0}] B).obj L}
    (hf : ∃ ψ, compAt ψ (constAt (D.ofEq e).hom L) = f) :
    ∃ ψ, compAt ψ (constAt (D'.ofEq e).hom L) = f := by
  subst e
  obtain ⟨ψ, rfl⟩ := hf
  obtain ⟨φ, hφ⟩ := h
  refine ⟨compAt ψ (constAt φ L), (compAt_assoc _ _ _).trans (congrArg (compAt ψ) ?_)⟩
  exact (map_compAt _ φ D'.hom).symm.trans (congrArg (fun g ↦ constAt g L) hφ)

/-- A part contains the simplices of the slice landing in the parts factoring through it. -/
theorem landing_le {D D' : Sub (point v)}
    (h : ∃ φ : (D.obj ⟶[SSet.{0}] D'.obj).obj (op ⦋0⦌), compAt φ D'.hom = D.hom) :
    landing D ≤ landing D' :=
  fun _ _ hx z w e hw hz L p ↦ exists_factor_trans e h (hx z w e hw hz L p)

variable {T K : SSet.{u}} (part : T _⦋0⦌ → Sub (point v)) (j : K ⟶ SSet.overVertex v)

/-- The arrows of a family of parts factor through each other along the edges. -/
def IsPartFamily : Prop :=
  ∀ e : T _⦋1⦌, ∃ φ : ((part (T.δ 1 e)).obj ⟶[SSet.{0}] (part (T.δ 0 e)).obj).obj (op ⦋0⦌),
    compAt φ (part (T.δ 0 e)).hom = (part (T.δ 1 e)).hom

/-- The parts at the vertices of a simplex. -/
abbrev partsAt (t : T.obj m) (i : Fin (m.unop.len + 1)) : Sub (point v) :=
  part (T.map (SimplexCategory.const ⦋0⦌ m.unop i).op t)

/-- The simplices landing in the parts, at the vertices of `T`. -/
abbrev landingFamily (t : T _⦋0⦌) : K.Subcomplex :=
  (landing (part t)).preimage j

variable {part j}

theorem IsPartFamily.isMonotone (hp : IsPartFamily part) (t : T.obj m) :
    IsMonotone (partsAt part t) := fun i k hik ↦ by
  have key : ∀ (a : Fin 2) (b : Fin (m.unop.len + 1)), ![k, i] a = b →
      T.δ a (T.map (SimplexCategory.mkOfLe i k hik).op t) =
        T.map (SimplexCategory.const ⦋0⦌ m.unop b).op t := fun a b hb ↦ by
    show T.map _ (T.map _ t) = _
    rw [← Functor.map_comp_apply]
    refine congrArg (fun g ↦ T.map g t) (Quiver.Hom.unop_inj ?_)
    refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun c ↦ ?_))
    fin_cases c
    fin_cases a <;> exact hb
  have h := hp (T.map (SimplexCategory.mkOfLe i k hik).op t)
  rw [key 1 i rfl, key 0 k rfl] at h
  exact h

theorem IsPartFamily.landingFamily_le (hp : IsPartFamily part) (e : T _⦋1⦌) :
    landingFamily part j (T.δ 1 e) ≤ landingFamily part j (T.δ 0 e) :=
  fun _ _ hx ↦ landing_le (hp e) _ hx

theorem partsAt_map (g : m ⟶ m') (t : T.obj m) :
    partsAt part (T.map g t) = partsAt part t ∘ g.unop.toOrderHom := funext fun i ↦ by
  refine congrArg part ?_
  rw [← Functor.map_comp_apply]
  exact congrArg (fun f ↦ T.map f t) (Quiver.Hom.unop_inj (SimplexCategory.const_comp _ _ _))

theorem fill_congr {x : (SSet.overVertex v).obj m} {D D' : Fin (m.unop.len + 1) → Sub (point v)}
    {τ : m.unop ⟶ ⦋2⦌} (h : D = D') (hD : IsMonotone D) (hD' : IsMonotone D')
    (hx : ∀ i, x ∈ (landing (D i)).obj m) (hx' : ∀ i, x ∈ (landing (D' i)).obj m) :
    fill x D τ hD hx = fill x D' τ hD' hx' := by
  subst h
  rfl

/-- The triangle on the mapping simplex: a simplex, the sources of the parts, the vertex. -/
noncomputable def triangle (hp : IsPartFamily part) :
    (SSet.mappingSimplex (landingFamily part j) : SSet.{u}) ⊗ Δ[2] ⟶
      SimplicialNerve (ForgetEnrichment SSet.{0} C) where
  app m := ↾fun q ↦ fill (j.app m q.1.1.2) (partsAt part q.1.1.1)
    (SSet.stdSimplex.objEquiv q.2) (hp.isMonotone _) fun i ↦ q.1.2 i
  naturality m m' g := ConcreteCategory.hom_ext _ _ fun q ↦ by
    let q' := ((SSet.mappingSimplex (landingFamily part j) : SSet.{u}) ⊗ Δ[2]).map g q
    show fill (j.app m' q'.1.1.2) (partsAt part q'.1.1.1) (SSet.stdSimplex.objEquiv q'.2)
        (hp.isMonotone _) (fun i ↦ q'.1.2 i) =
      (SimplicialNerve (ForgetEnrichment SSet.{0} C)).map g (fill (j.app m q.1.1.2)
        (partsAt part q.1.1.1) (SSet.stdSimplex.objEquiv q.2) (hp.isMonotone _) fun i ↦ q.1.2 i)
    have hj : (SSet.overVertex v).map g (j.app m q.1.1.2) = j.app m' q'.1.1.2 :=
      (NatTrans.naturality_apply j g q.1.1.2).symm
    have hD : partsAt part q'.1.1.1 = partsAt part q.1.1.1 ∘ g.unop.toOrderHom :=
      partsAt_map g q.1.1.1
    have hm : IsMonotone (partsAt part q.1.1.1 ∘ g.unop.toOrderHom) := hD ▸ hp.isMonotone _
    have hland : ∀ i, (SSet.overVertex v).map g (j.app m q.1.1.2) ∈
        (landing (partsAt part q.1.1.1 (g.unop.toOrderHom i))).obj m' := fun i ↦ by
      rw [hj]
      exact Eq.mp (congrArg (fun D ↦ _ ∈ (landing D).obj m') (congrFun hD i)) (q'.1.2 i)
    rw [map_fill g (hp.isMonotone _) (fun i ↦ q.1.2 i) hm hland]
    revert hm hland
    rw [hj]
    intro hm hland
    exact fill_congr hD _ hm _ hland

/-- The simplex constant at the vertex. -/
noncomputable abbrev constSimplex (m : SimplexCategoryᵒᵖ) :
    (SimplicialNerve (ForgetEnrichment SSet.{0} C)).obj m :=
  (SimplicialNerve (ForgetEnrichment SSet.{0} C)).map (SimplexCategory.const m.unop ⦋0⦌ 0).op v

/-- The parts over the start of the cylinder, the identity over its end. -/
noncomputable def endCorner (D : Fin (m.unop.len + 1) → Sub (point v)) (τ : m.unop ⟶ ⦋1⦌)
    (i : SimplicialThickening (ULift.{0} (Fin (m.unop.len + 1)))) :
    Sub (objAt (constSimplex (v := v) m) i) :=
  if τ.toOrderHom i.as.down = 0 then D i.as.down else Sub.refl _

theorem lifts_endCorner {D : Fin (m.unop.len + 1) → Sub (point v)} (hD : IsMonotone D)
    (τ : m.unop ⟶ ⦋1⦌) : Lifts (constSimplex (v := v) m) (endCorner D τ) := by
  intro a b L p
  have hab : a.as.down ≤ b.as.down := ULift.down_le.2
    (SimplicialThickening.Path.le (i := a.as) (j := b.as) (p.obj 0))
  let F := SimplicialThickening.functor
    (SimplexCategory.const m.unop ⦋0⦌ 0).toOrderHom.uliftMap
  by_cases hb : τ.toOrderHom b.as.down = 0
  · have ha : τ.toOrderHom a.as.down = 0 :=
      le_antisymm (hb ▸ τ.toOrderHom.monotone hab) (Fin.zero_le _)
    rw [show endCorner D τ b = D b.as.down from if_pos hb,
      show endCorner D τ a = D a.as.down from if_pos ha]
    exact exists_lift_self (σ := v) (a := F.obj a) (b := F.obj b) rfl rfl rfl _ _ (hD _ _ hab) L
      ((F.map a b).app L p)
  · rw [show endCorner D τ b = Sub.refl _ from if_neg hb]
    refine ⟨compAt (constAt (endCorner D τ a).hom L)
      (((constSimplex (v := v) m).map a b).app L p), ?_⟩
    exact (congrArg (compAt _) (constAt_eId _ L)).trans (coherentTriangle.comp_eId_apply _)

/-- The cylinder from the sources of the parts to the vertex. -/
noncomputable def partCylinder (hp : IsPartFamily part) :
    T ⊗ Δ[1] ⟶ SimplicialNerve (ForgetEnrichment SSet.{0} C) where
  app m := ↾fun q ↦ lift (constSimplex (v := v) m)
    (endCorner (partsAt part q.1) (SSet.stdSimplex.objEquiv q.2))
    (lifts_endCorner (hp.isMonotone _) _)
  naturality m m' g := ConcreteCategory.hom_ext _ _ fun q ↦ by
    show lift _ (endCorner (partsAt part (T.map g q.1))
        (g.unop ≫ SSet.stdSimplex.objEquiv q.2)) (lifts_endCorner (hp.isMonotone _) _) =
      (SimplicialNerve (ForgetEnrichment SSet.{0} C)).map g
        (lift _ (endCorner (partsAt part q.1) (SSet.stdSimplex.objEquiv q.2))
          (lifts_endCorner (hp.isMonotone _) _))
    have e : constSimplex (v := v) m' =
        (SimplicialNerve (ForgetEnrichment SSet.{0} C)).map g (constSimplex (v := v) m) := by
      rw [← Functor.map_comp_apply]
      exact congrArg (fun k ↦ (SimplicialNerve _).map k v)
        (Quiver.Hom.unop_inj (Subsingleton.elim _ _))
    rw [map_lift]
    refine lift_congr e (fun a ↦ ?_) _ _
    let a' := (SimplicialThickening.functor g.unop.toOrderHom.uliftMap).obj a
    let τ := SSet.stdSimplex.objEquiv q.2
    show endCorner (partsAt part (T.map g q.1)) (g.unop ≫ τ) a ≍
      endCorner (partsAt part q.1) τ a'
    rw [partsAt_map]
    by_cases h : τ.toOrderHom a'.as.down = 0
    · exact (heq_of_eq (if_pos h)).trans (heq_of_eq (if_pos h : endCorner _ τ a' = _)).symm
    · exact (heq_of_eq (if_neg h)).trans (heq_of_eq (if_neg h : endCorner _ τ a' = _)).symm

end Canon.coherentNerve
