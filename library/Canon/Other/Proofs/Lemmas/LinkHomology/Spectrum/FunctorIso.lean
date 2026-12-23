import Canon.Other.Proofs.Lemmas.LinkHomology.Spectrum.HocolimMap
import Canon.Other.Proofs.LinkHomology.Spectrum.Realization

/-!
# Isomorphic cube functors have the same refinements and realisations

An isomorphism of cube functors relabels the generators and the span elements compatibly with the
comparison bijections. It carries each spatial refinement to one of the other functor, and the
realisations of the two are based homeomorphic.
-/

noncomputable section

namespace Canon

namespace LinkHomology

open scoped unitInterval

namespace BurnsideCubeFunctor

variable {n : ℕ}

/-- An isomorphism of cube functors: bijections of generators and of span elements that commute
with sources, targets and comparison bijections. -/
structure Iso (F G : BurnsideCubeFunctor n) where
  /-- The bijection of generators at a vertex. -/
  obj : ∀ v, F.obj v ≃ G.obj v
  /-- The bijection of span elements along a morphism. -/
  hom : ∀ {u v : CubeVertex n} (h : v < u), F.hom u v h ≃ G.hom u v h
  src_hom : ∀ {u v : CubeVertex n} (h : v < u) (a : F.hom u v h),
    G.src (hom h a) = obj u (F.src a)
  tgt_hom : ∀ {u v : CubeVertex n} (h : v < u) (a : F.hom u v h),
    G.tgt (hom h a) = obj v (F.tgt a)
  comp_hom : ∀ {u v w : CubeVertex n} (huv : v < u) (hvw : w < v) (a : F.hom u v huv)
    (b : F.hom v w hvw) (hab : F.src b = F.tgt a),
    hom (hvw.trans huv) (F.comp huv hvw ⟨(b, a), hab⟩) =
      G.comp huv hvw ⟨(hom hvw b, hom huv a), by rw [src_hom, tgt_hom, hab]⟩

namespace Iso

variable {F G H : BurnsideCubeFunctor n}

/-- The inverse of an isomorphism. -/
def symm (e : Iso F G) : Iso G F where
  obj v := (e.obj v).symm
  hom h := (e.hom h).symm
  src_hom h a := by
    rw [Equiv.eq_symm_apply, ← e.src_hom h, Equiv.apply_symm_apply]
  tgt_hom h a := by
    rw [Equiv.eq_symm_apply, ← e.tgt_hom h, Equiv.apply_symm_apply]
  comp_hom huv hvw a b hab := by
    rw [Equiv.symm_apply_eq, e.comp_hom]
    simp

/-- The composite of two isomorphisms. -/
def trans (e : Iso F G) (f : Iso G H) : Iso F H where
  obj v := (e.obj v).trans (f.obj v)
  hom h := (e.hom h).trans (f.hom h)
  src_hom h a := by simp [f.src_hom, e.src_hom]
  tgt_hom h a := by simp [f.tgt_hom, e.tgt_hom]
  comp_hom huv hvw a b hab := by
    simp only [Equiv.trans_apply, e.comp_hom, f.comp_hom]

end Iso

end BurnsideCubeFunctor

namespace SphereWedge

variable {k : ℕ} {X Y X' Y' A A' : Type}

/-- Wedges of spheres on sets in bijection are homeomorphic. -/
def congr (rel : X ≃ Y) : SphereWedge k X ≃ₜ SphereWedge k Y where
  toFun := Quot.map (Sum.map (fun z => ⟨rel z.1, z.2⟩) id) (by
    rintro _ _ ⟨z, rfl, rfl, hz⟩
    exact ⟨_, rfl, rfl, hz⟩)
  invFun := Quot.map (Sum.map (fun z => ⟨rel.symm z.1, z.2⟩) id) (by
    rintro _ _ ⟨z, rfl, rfl, hz⟩
    exact ⟨_, rfl, rfl, hz⟩)
  left_inv := Quot.ind (by
    rintro (⟨x, p⟩ | _)
    · exact congrArg (fun x' => mk x' p) (rel.symm_apply_apply x)
    · rfl)
  right_inv := Quot.ind (by
    rintro (⟨x, p⟩ | _)
    · exact congrArg (fun x' => mk x' p) (rel.apply_symm_apply x)
    · rfl)
  continuous_toFun := continuous_quot_lift _ (continuous_quot_mk.comp
    ((continuous_sigma fun x => @continuous_sigmaMk Y (fun _ => Fin k → I) _ (rel x)).sumMap
      continuous_id))
  continuous_invFun := continuous_quot_lift _ (continuous_quot_mk.comp
    ((continuous_sigma fun y =>
      @continuous_sigmaMk X (fun _ => Fin k → I) _ (rel.symm y)).sumMap continuous_id))

/-- Relabelling the spheres and the boxes commutes with box maps. -/
theorem boxMap_congr {s : A → X} {s' : A' → X'} (t : A → Y) (t' : A' → Y') (e : BoxSpace k s)
    (e' : BoxSpace k s') (rel : X ≃ X') (rel₂ : Y ≃ Y') (α : A ≃ A')
        (hs : ∀ a, s' (α a) = rel (s a))
    (ht : ∀ a, t' (α a) = rel₂ (t a)) (hbox : ∀ a, e'.box (α a) = e.box a) (z : SphereWedge k X) :
    boxMap t' e' (congr rel z) = congr rel₂ (boxMap t e z) := by
  induction z using Quot.ind with
  | mk z =>
    rcases z with ⟨x, p⟩ | u
    swap
    · rfl
    show boxMapAux t' e' (rel x) p = congr rel₂ (boxMapAux t e x p)
    by_cases h : ∃ a, s a = x ∧ (fun i => (p i : ℝ)) ∈ (e.box a).openSet
    · obtain ⟨a, ha, hp⟩ := h
      rw [boxMapAux_of_mem t e ha (openSet_subset_toSet _ hp),
        boxMapAux_of_mem t' e' ((hs a).trans (congrArg rel ha))
          (openSet_subset_toSet _ ((hbox a).symm ▸ hp)), hbox, ht]
      rfl
    · rw [boxMapAux, boxMapAux, dif_neg h, dif_neg]
      · rfl
      · rintro ⟨a', ha', hp⟩
        obtain ⟨a, rfl⟩ := α.surjective a'
        exact h ⟨a, rel.injective ((hs a).symm.trans ha'), hbox a ▸ hp⟩

end SphereWedge

namespace HomotopyCoherentDiagram

variable {P : Type} [PartialOrder P] {D E : HomotopyCoherentDiagram P}

/-- A strictly natural family of based homeomorphisms gives a homeomorphism of homotopy
colimits. -/
def hocolimCongr (φ : ∀ x, D.space x ≃ₜ E.space x) (hbase : ∀ x, φ x (D.base x) = E.base x)
    (hmap : ∀ {x y : P} {m : ℕ} {c : Fin m → P} (hc : IsChainBetween x c y) (t : Fin m → I)
      (p : D.space x), φ y (D.map hc (t, p)) = E.map hc (t, φ x p)) :
    D.Hocolim ≃ₜ E.Hocolim where
  toFun := Hom.hocolimMap
    ⟨fun x => (φ x : C(D.space x, E.space x)), hbase, fun hc t p => (hmap hc t p).symm⟩
  invFun := Hom.hocolimMap
    ⟨fun x => ((φ x).symm : C(E.space x, D.space x)),
      fun x => (φ x).symm_apply_eq.2 (hbase x).symm,
      fun hc t p => ((φ _).symm_apply_eq.2 (by simp [hmap])).symm⟩
  left_inv := Quot.ind (by
    rintro (⟨C, t, p⟩ | _)
    · exact congrArg (fun q => Quot.mk D.CellRel (Sum.inl ⟨C, t, q⟩)) ((φ C.top).symm_apply_apply p)
    · rfl)
  right_inv := Quot.ind (by
    rintro (⟨C, t, p⟩ | _)
    · exact congrArg (fun q => Quot.mk E.CellRel (Sum.inl ⟨C, t, q⟩)) ((φ C.top).apply_symm_apply p)
    · rfl)
  continuous_toFun := ContinuousMap.continuous _
  continuous_invFun := ContinuousMap.continuous _

end HomotopyCoherentDiagram

namespace SpatialRefinement

variable {n k : ℕ} {F G : BurnsideCubeFunctor n}

/-- A refinement carried along an isomorphism of functors: the same boxes under the new
labels. -/
def transport (e : BurnsideCubeFunctor.Iso F G) (r : SpatialRefinement F k) :
    SpatialRefinement G k where
  boxes {u w m c} hc :=
    ⟨fun t => ⟨fun a => (r.boxes hc t).box ((e.hom hc.1).symm a),
      fun a => (r.boxes hc t).subset_unit _,
      fun a a' hne hs => (r.boxes hc t).disjoint _ _ ((e.hom hc.1).symm.injective.ne hne) (by
        refine (e.obj u).injective ?_
        rw [← e.src_hom, ← e.src_hom, Equiv.apply_symm_apply, Equiv.apply_symm_apply, hs])⟩,
      BoxSpace.isInducing_box.continuous_iff.2 (continuous_pi fun a =>
        (BoxSpace.continuous_box ((e.hom hc.1).symm a)).comp (r.boxes hc).continuous)⟩
  boxes_one hc i t ht a := r.boxes_one hc i t ht _
  boxes_zero hc i t ht a b hab := by
    have h : F.src ((e.hom (hc.after i).1).symm b) = F.tgt ((e.hom (hc.before i).1).symm a) := by
      refine (e.obj _).injective ?_
      rw [← e.src_hom, ← e.tgt_hom, Equiv.apply_symm_apply, Equiv.apply_symm_apply, hab]
    show (r.boxes hc t).box ((e.hom hc.1).symm
      (G.comp (hc.before i).1 (hc.after i).1 ⟨(b, a), hab⟩)) = _
    have : (e.hom hc.1).symm (G.comp (hc.before i).1 (hc.after i).1 ⟨(b, a), hab⟩) =
        F.comp (hc.before i).1 (hc.after i).1
          ⟨((e.hom (hc.after i).1).symm b, (e.hom (hc.before i).1).symm a), h⟩ := by
      rw [Equiv.symm_apply_eq, e.comp_hom]
      simp
    rw [this]
    exact r.boxes_zero hc i t ht _ _ h

/-- The spaces of the two extended diagrams correspond. -/
def transportSpace (e : BurnsideCubeFunctor.Iso F G) (r : SpatialRefinement F k) :
    ∀ x : CubePlus n, r.diagram.space x ≃ₜ (r.transport e).diagram.space x
  | some v => SphereWedge.congr (e.obj v)
  | none => @Homeomorph.refl _ (r.diagram.topologicalSpace none)

/-- Carrying a refinement along an isomorphism keeps the realisation up to based
homeomorphism. -/
theorem exists_realization_homeomorph (e : BurnsideCubeFunctor.Iso F G)
    (r : SpatialRefinement F k) :
    ∃ h : r.Realization ≃ₜ (r.transport e).Realization,
      h (Realization.basePoint r) = Realization.basePoint (r.transport e) := by
  refine ⟨HomotopyCoherentDiagram.hocolimCongr (transportSpace e r) ?_ ?_, rfl⟩
  · rintro (- | v) <;> rfl
  · rintro (- | u) (- | w) m c hc t p
    · exact absurd hc.1 CubePlus.not_lt_star
    · exact absurd hc.1 CubePlus.not_lt_star
    · rfl
    · exact (SphereWedge.boxMap_congr (k := k) F.tgt G.tgt
        (r.boxes (CubePlus.isChainBetween_toVertex hc) t)
        ((r.transport e).boxes (CubePlus.isChainBetween_toVertex hc) t) (e.obj u) (e.obj w)
        (e.hom _) (e.src_hom _) (e.tgt_hom _)
        (fun a => congrArg (r.boxes _ t).box ((e.hom _).symm_apply_apply a)) p).symm

end SpatialRefinement

end LinkHomology

end Canon

end
