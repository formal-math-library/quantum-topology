import Canon.Other.Proofs.Lemmas.HigherCategory.MappingSpace.Postcomp
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.InnerAnodyne
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.Classification.Vertices

/-!
# Maps of vertices of discrete fibrations

A map of simplicial spaces is a discrete fibration when restriction along every monomorphism of
discrete simplicial spaces, relative to the map, is a Kan fibration. Between discretely fibrant
Segal spaces such a map gives a trivial fibration of vertices as soon as it is surjective on
objects and, relative to the ends, trivial on edges: a boundary of higher dimension is an inner
horn with one face attached along a boundary of one dimension less.
-/

open CategoryTheory Simplicial Opposite Limits HomotopicalAlgebra
open SSet.modelCategoryQuillen

attribute [local simp] pullback.lift_fst pullback.lift_snd pullback.lift_fst_assoc
  pullback.lift_snd_assoc

universe u

namespace Canon.SimplicialSpace

variable {X Y : SimplicialSpace.{u}} (F : X ⟶ Y) {K L M : SSet.{u}}

/-- Maps out of a discrete simplicial space into a map of simplicial spaces. -/
noncomputable abbrev discretePostcomp (K : SSet.{u}) :
    mapSpace (discreteSpace K) X ⟶ mapSpace (discreteSpace K) Y :=
  mapSpace.postcomp (discreteSpace K) F

/-- Postcomposition commutes with restriction. -/
theorem discretePostcomp_precomp (c : K ⟶ L) :
    discretePostcomp F L ≫ mapSpace.precomp (discreteSpaceMap c) Y =
      mapSpace.precomp (discreteSpaceMap c) X ≫ discretePostcomp F K :=
  rfl

variable {F} in
/-- The image of the point of a map into the vertices. -/
theorem postcomp_mapPoint (u : K ⟶ X.levelVertices) :
    (discretePostcomp F K).app _ (mapPoint u) = mapPoint (u ≫ levelVerticesMap F) := by
  have e : (discreteHomEquiv K Y).symm (u ≫ levelVerticesMap F) =
      (discreteHomEquiv K X).symm u ≫ F := by
    refine (discreteHomEquiv K Y).injective ((Equiv.apply_symm_apply _ _).trans ?_)
    refine Eq.trans ?_ (congrArg (· ≫ levelVerticesMap F)
      ((discreteHomEquiv K X).apply_symm_apply u)).symm |>.trans rfl
    rfl
  rw [mapPoint, mapPoint, e]
  exact NatTrans.ext (funext fun j ↦ Category.assoc _ _ _)

/-- Restriction along a map of simplicial sets relative to a map of simplicial spaces. -/
noncomputable def relativeRestriction (c : K ⟶ L) :
    mapSpace (discreteSpace L) X ⟶
      pullback (mapSpace.precomp (discreteSpaceMap c) Y) (discretePostcomp F K) :=
  pullback.lift (discretePostcomp F L) (mapSpace.precomp (discreteSpaceMap c) X)
    (discretePostcomp_precomp F c)

/-- A map of simplicial spaces relative to which restriction along every monomorphism is a Kan
fibration. -/
def IsDiscreteFibration : Prop :=
  ∀ ⦃K L : SSet.{u}⦄ (c : K ⟶ L), Mono c → Fibration (relativeRestriction F c)

variable {F}

/-- The target of a relative restriction along a monomorphism into discretely fibrant simplicial
spaces is a Kan complex. -/
theorem kanComplex_relativeTarget (hX : X.IsDiscretelyFibrant) (hY : Y.IsDiscretelyFibrant)
    (c : K ⟶ L) [Mono c] :
    SSet.KanComplex (pullback (mapSpace.precomp (discreteSpaceMap c) Y)
        (discretePostcomp F K)) := by
  have := hY c inferInstance
  have := hX.kanComplex_mapSpace K
  have := fibration_pullback_snd (mapSpace.precomp (discreteSpaceMap c) Y) (discretePostcomp F K)
  exact isFibrant_of_fibration
    (pullback.snd (mapSpace.precomp (discreteSpaceMap c) Y) (discretePostcomp F K))

/-- If restriction along a monomorphism is a trivial fibration in both, so is the relative one. -/
theorem rlp_relativeRestriction (hF : IsDiscreteFibration F) (hX : X.IsDiscretelyFibrant)
    (hY : Y.IsDiscretelyFibrant) (c : K ⟶ L) [Mono c] (h : X.restrictionEquivalences c)
    (h' : Y.restrictionEquivalences c) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp (relativeRestriction F c) := by
  have := hF c inferInstance
  have := kanComplex_relativeTarget (F := F) hX hY c
  refine IsWeakEquivalence.rlp_of_fibration ?_
  have hs : IsWeakEquivalence
      (pullback.snd (mapSpace.precomp (discreteSpaceMap c) Y) (discretePostcomp F K)) :=
    .of_rlp (MorphismProperty.of_isPullback (IsPullback.of_hasPullback _ _) h')
  refine (IsWeakEquivalence.comp_iff_left hs).1 ?_
  rw [relativeRestriction, pullback.lift_snd]
  exact .of_rlp h

/-- Relative trivial fibrations cancel. -/
theorem rlp_relativeRestriction_right (hF : IsDiscreteFibration F) (hX : X.IsDiscretelyFibrant)
    (hY : Y.IsDiscretelyFibrant) {c : K ⟶ L} {d : L ⟶ M} [Mono c] [Mono d]
    (hc : (MorphismProperty.monomorphisms SSet.{u}).rlp (relativeRestriction F c))
    (hcd : (MorphismProperty.monomorphisms SSet.{u}).rlp (relativeRestriction F (c ≫ d))) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp (relativeRestriction F d) := by
  have := hF d inferInstance
  have := kanComplex_relativeTarget (F := F) hX hY d
  refine IsWeakEquivalence.rlp_of_fibration ?_
  have e : mapSpace.precomp (discreteSpaceMap (c ≫ d)) Y =
      mapSpace.precomp (discreteSpaceMap d) Y ≫ mapSpace.precomp (discreteSpaceMap c) Y := by
    rw [← mapSpace.precomp_comp, ← Functor.whiskerRight_comp]
  let b : pullback (mapSpace.precomp (discreteSpaceMap d) Y) (discretePostcomp F L) ⟶
      pullback (mapSpace.precomp (discreteSpaceMap (c ≫ d)) Y) (discretePostcomp F K) :=
    pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ mapSpace.precomp (discreteSpaceMap c) X)
      (by rw [e, ← Category.assoc, pullback.condition, Category.assoc, Category.assoc,
        discretePostcomp_precomp])
  let t : pullback (mapSpace.precomp (discreteSpaceMap (c ≫ d)) Y) (discretePostcomp F K) ⟶
      pullback (mapSpace.precomp (discreteSpaceMap c) Y) (discretePostcomp F K) :=
    pullback.lift (pullback.fst _ _ ≫ mapSpace.precomp (discreteSpaceMap d) Y) (pullback.snd _ _)
      (by rw [Category.assoc, ← e, pullback.condition])
  have pb : IsPullback b (pullback.snd _ _) t (relativeRestriction F c) := by
    refine IsPullback.of_right
      (h₁₂ := pullback.fst _ _) (v₁₁ := pullback.snd _ _) (v₁₂ := t)
      (h₂₂ := pullback.fst (mapSpace.precomp (discreteSpaceMap c) Y) (discretePostcomp F K)) ?_ ?_
      (IsPullback.of_bot (h₂₁ := pullback.fst _ _)
        (h₃₁ := discretePostcomp F K) (by
          simpa [t, e] using IsPullback.of_hasPullback
            (mapSpace.precomp (discreteSpaceMap (c ≫ d)) Y) (discretePostcomp F K))
        (by simp [t]) (IsPullback.of_hasPullback _ _))
    · simpa [b, relativeRestriction] using
        IsPullback.of_hasPullback (mapSpace.precomp (discreteSpaceMap d) Y) (discretePostcomp F L)
    · refine pullback.hom_ext ?_ ?_
      · simp [b, t, relativeRestriction, pullback.condition]
      · simp [b, t, relativeRestriction]
  have hb : IsWeakEquivalence b := .of_rlp (MorphismProperty.of_isPullback pb.flip hc)
  refine (IsWeakEquivalence.comp_iff_left hb).1 ?_
  have e' : relativeRestriction F d ≫ b = relativeRestriction F (c ≫ d) := by
    refine pullback.hom_ext ?_ ?_
    · simp [b, relativeRestriction]
    · simp [b, relativeRestriction, ← mapSpace.precomp_comp]
  rw [e']
  exact .of_rlp hcd

/-- Relative trivial fibrations are stable under cobase change. -/
theorem rlp_relativeRestriction_of_isPushout {P Q R S : SSet.{u}} {a : P ⟶ Q} {b : P ⟶ R}
    {c : Q ⟶ S} {d : R ⟶ S} (sq : IsPushout a b c d)
    (h : (MorphismProperty.monomorphisms SSet.{u}).rlp (relativeRestriction F b)) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp (relativeRestriction F c) := by
  have pX := mapSpace.isPullback_precomp (isPushout_discreteSpaceMap sq) X
  have pY := mapSpace.isPullback_precomp (isPushout_discreteSpaceMap sq) Y
  let t : pullback (mapSpace.precomp (discreteSpaceMap c) Y) (discretePostcomp F Q) ⟶
      pullback (mapSpace.precomp (discreteSpaceMap b) Y) (discretePostcomp F P) :=
    pullback.lift (pullback.fst _ _ ≫ mapSpace.precomp (discreteSpaceMap d) Y)
      (pullback.snd _ _ ≫ mapSpace.precomp (discreteSpaceMap a) X)
      (by rw [Category.assoc, Category.assoc, ← pY.w, ← discretePostcomp_precomp,
        ← Category.assoc, pullback.condition, Category.assoc])
  have right : IsPullback (relativeRestriction F c ≫ pullback.snd _ _)
      (mapSpace.precomp (discreteSpaceMap d) X) (mapSpace.precomp (discreteSpaceMap a) X)
      (mapSpace.precomp (discreteSpaceMap b) X) := by
    simpa [relativeRestriction] using pX
  refine MorphismProperty.of_isPullback
    (IsPullback.mk' (fst := mapSpace.precomp (discreteSpaceMap d) X)
      (snd := relativeRestriction F c) (f := relativeRestriction F b) (g := t) ?_ ?_ ?_) h
  · refine pullback.hom_ext ?_ ?_
    · simp [t, relativeRestriction, discretePostcomp_precomp]
    · simp [t, relativeRestriction, pX.w]
  · intro T u u' h₁ h₂
    refine pX.hom_ext ?_ h₁
    have := h₂ =≫ pullback.snd _ _
    simpa [relativeRestriction] using this
  · intro T u v h₁
    refine ⟨pX.lift (v ≫ pullback.snd _ _) u ?_, pX.lift_snd _ _ _, ?_⟩
    · have := h₁ =≫ pullback.snd _ _
      simpa [t, relativeRestriction] using this.symm
    · refine pullback.hom_ext ?_ ?_
      · refine pY.hom_ext ?_ ?_
        · simp [relativeRestriction, discretePostcomp_precomp, pullback.condition]
        · have := h₁ =≫ pullback.fst _ _
          simpa [t, relativeRestriction, discretePostcomp_precomp] using this
      · simp [relativeRestriction]

/-- Maps into the vertices lift along a map relative restriction along which is surjective. -/
theorem exists_lift_of_mapPoint {c : K ⟶ L} {u : K ⟶ X.levelVertices} {v : L ⟶ Y.levelVertices}
    (z : (mapSpace (discreteSpace L) X) _⦋0⦌)
    (h₁ : (discretePostcomp F L).app _ z = mapPoint v)
    (h₂ : (mapSpace.precomp (discreteSpaceMap c) X).app _ z = mapPoint u) :
    ∃ l : L ⟶ X.levelVertices, c ≫ l = u ∧ l ≫ levelVerticesMap F = v := by
  obtain ⟨l, rfl⟩ := mapPoint_bijective.2 z
  exact ⟨l, mapPoint_bijective.1 h₂, mapPoint_bijective.1 ((postcomp_mapPoint l).symm.trans h₁)⟩

/-- Maps into the vertices lift along a map relative restriction along which is a trivial
fibration. -/
theorem exists_lift_of_rlp_relativeRestriction {c : K ⟶ L}
    (h : (MorphismProperty.monomorphisms SSet.{u}).rlp (relativeRestriction F c))
    (u : K ⟶ X.levelVertices) (v : L ⟶ Y.levelVertices) (w : u ≫ levelVerticesMap F = c ≫ v) :
    ∃ l : L ⟶ X.levelVertices, c ≫ l = u ∧ l ≫ levelVerticesMap F = v := by
  have := h (⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι (inferInstanceAs (Mono _))
  have sq : CommSq (SSet.Subcomplex.isInitialBot.to _) (⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι
      (relativeRestriction F c) (pullback.lift (SSet.yonedaEquiv.symm (mapPoint v))
        (SSet.yonedaEquiv.symm (mapPoint u)) (SSet.yonedaEquiv.injective (by
          rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
            Equiv.apply_symm_apply]
          exact ((postcomp_mapPoint u).trans (congrArg mapPoint w)).symm))) :=
    ⟨SSet.Subcomplex.isInitialBot.hom_ext _ _⟩
  have e₁ := sq.fac_right =≫ pullback.fst _ _
  have e₂ := sq.fac_right =≫ pullback.snd _ _
  simp only [relativeRestriction, Category.assoc, pullback.lift_fst, pullback.lift_snd] at e₁ e₂
  refine exists_lift_of_mapPoint (SSet.yonedaEquiv sq.lift) ?_ ?_
  · exact (SSet.yonedaEquiv_comp _ _).symm.trans
      ((congrArg SSet.yonedaEquiv e₁).trans (Equiv.apply_symm_apply _ _))
  · exact (SSet.yonedaEquiv_comp _ _).symm.trans
      ((congrArg SSet.yonedaEquiv e₂).trans (Equiv.apply_symm_apply _ _))

open SSet.stdSimplex in
/-- A discrete fibration of discretely fibrant Segal spaces which is trivial relative to the
ends on edges is trivial relative to every boundary of higher dimension. -/
theorem rlp_relativeRestriction_boundary (hF : IsDiscreteFibration F)
    (hX : X.IsDiscretelyFibrant) (hY : Y.IsDiscretelyFibrant) (sX : X.IsSegalSpace)
    (sY : Y.IsSegalSpace)
    (h₁ : (MorphismProperty.monomorphisms SSet.{u}).rlp
      (relativeRestriction F (∂Δ[1] : SSet.Subcomplex Δ[1]).ι)) :
    ∀ n : ℕ, (MorphismProperty.monomorphisms SSet.{u}).rlp
      (relativeRestriction F (∂Δ[n + 1] : SSet.Subcomplex Δ[n + 1]).ι) := by
  intro n
  induction n with
  | zero => exact h₁
  | succ n ih =>
    let φ : (⦋n + 1⦌ : SimplexCategory) ⟶ ⦋n + 2⦌ := SimplexCategory.δ (1 : Fin (n + 3))
    let p := SSet.stdSimplex.{u}.map φ
    have := mono_stdSimplexMap φ
    have hΛ : (Λ[n + 2, 1] : (Δ[n + 2] : SSet.{u}).Subcomplex) ≤ ∂Δ[n + 2] := by
      rw [SSet.horn_eq_iSup, SSet.boundary_eq_iSup]
      exact iSup_le fun j ↦ le_iSup (fun j : Fin (n + 3) ↦ face {j}ᶜ) j.1
    have hU : Λ[n + 2, 1] ⊔ SSet.Subcomplex.range p = (∂Δ[n + 2] : SSet.Subcomplex Δ[n + 2]) := by
      have hr : SSet.Subcomplex.range p = face {(1 : Fin (n + 3))}ᶜ := by
        rw [range_stdSimplexMap]
        refine congrArg face ?_
        exact Fin.image_succAbove_univ (1 : Fin (n + 3))
      rw [hr, SSet.horn_eq_iSup, SSet.boundary_eq_iSup]
      refine le_antisymm (sup_le (iSup_le fun j ↦ le_iSup (fun j : Fin (n + 3) ↦ face {j}ᶜ) j.1)
        (le_iSup (fun j : Fin (n + 3) ↦ face {j}ᶜ) 1)) (iSup_le fun j ↦ ?_)
      by_cases hj : j = 1
      · exact hj ▸ le_sup_right
      · exact le_sup_of_le_left (le_iSup_of_le ⟨j, hj⟩ le_rfl)
    have hI : Λ[n + 2, 1] ⊓ SSet.Subcomplex.range p = (∂Δ[n + 1]).image p := by
      have hr : SSet.Subcomplex.range p = face {(1 : Fin (n + 3))}ᶜ := by
        rw [range_stdSimplexMap]
        exact congrArg face (Fin.image_succAbove_univ (1 : Fin (n + 3)))
      rw [hr, SSet.horn_eq_iSup, SSet.boundary_eq_iSup, SSet.Subcomplex.image_iSup]
      simp only [image_face, p]
      refine le_antisymm (fun d x hx ↦ ?_) (iSup_le fun j ↦ le_inf ?_ ?_)
      · simp only [Subfunctor.min_obj, Set.mem_inter_iff, Subfunctor.iSup_obj, Set.mem_iUnion] at hx
        obtain ⟨⟨j, hj⟩, hx'⟩ := hx
        obtain ⟨i, hi⟩ := Fin.exists_succAbove_eq (Set.mem_compl_singleton_iff.1 j.2)
        simp only [Subfunctor.iSup_obj, Set.mem_iUnion]
        refine ⟨i, ?_⟩
        induction d using Opposite.rec with | _ d
        induction d using SimplexCategory.rec with | _ d
        refine (mem_face_iff _ _).2 fun l ↦ ?_
        have h₂ := (mem_face_iff _ _).1 hj l
        have h₃ := (mem_face_iff _ _).1 hx' l
        simp only [Finset.mem_compl, Finset.mem_singleton] at h₂ h₃
        obtain ⟨q, hq⟩ := Fin.exists_succAbove_eq h₃
        refine Finset.mem_image.2 ⟨q, ?_, hq⟩
        simp only [Finset.mem_compl, Finset.mem_singleton]
        rintro rfl
        exact h₂ (hq.symm.trans hi)
      · refine le_iSup_of_le ⟨(1 : Fin (n + 3)).succAbove j, Fin.succAbove_ne _ _⟩
          ((face_le_face_iff _ _).2 fun x hx ↦ ?_)
        obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hx
        simp only [Finset.mem_compl, Finset.mem_singleton] at hq ⊢
        exact fun h ↦ hq (Fin.succAbove_right_injective h)
      · refine (face_le_face_iff _ _).2 fun x hx ↦ ?_
        obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hx
        simp only [Finset.mem_compl, Finset.mem_singleton]
        exact Fin.succAbove_ne _ _
    have : Mono ((∂Δ[n + 1] : SSet.Subcomplex Δ[n + 1]).toImage p) :=
      mono_of_mono_fac (SSet.Subcomplex.toImage_ι _ p)
    have : IsIso ((∂Δ[n + 1] : SSet.Subcomplex Δ[n + 1]).toImage p) :=
      isIso_of_mono_of_epi _
    have sq : SSet.Subcomplex.BicartSq ((∂Δ[n + 1] : SSet.Subcomplex Δ[n + 1]).image p)
        Λ[n + 2, 1] (SSet.Subcomplex.range p) ∂Δ[n + 2] := ⟨hU, hI⟩
    have po : IsPushout
        ((∂Δ[n + 1] : SSet.Subcomplex Δ[n + 1]).toImage p ≫ SSet.Subcomplex.homOfLE sq.le₁₂)
        (∂Δ[n + 1] : SSet.Subcomplex Δ[n + 1]).ι (SSet.Subcomplex.homOfLE sq.le₂₄)
        (SSet.Subcomplex.toRange p ≫ SSet.Subcomplex.homOfLE sq.le₃₄) := by
      refine sq.isPushout.of_iso (asIso ((∂Δ[n + 1] : SSet.Subcomplex Δ[n + 1]).toImage p)).symm
        (Iso.refl _) (asIso (SSet.Subcomplex.toRange p)).symm (Iso.refl _) ?_ ?_ (by simp) ?_
      · simp
      · rw [Iso.symm_hom, Iso.symm_hom, asIso_inv, asIso_inv, IsIso.comp_inv_eq, Category.assoc,
          IsIso.eq_inv_comp, ← cancel_mono (SSet.Subcomplex.range p).ι]
        rfl
      · simp
    have h := rlp_relativeRestriction_of_isPushout po ih
    refine rlp_relativeRestriction_right hF hX hY h ?_
    have hin := SSet.innerAnodyneExtensions.horn_ι (i := (1 : Fin (n + 3)))
      Fin.zero_lt_one (by simp [Fin.lt_def])
    rw [SSet.Subcomplex.homOfLE_ι]
    exact rlp_relativeRestriction hF hX hY _
      (restrictionEquivalences_of_innerAnodyne hX sX hin)
      (restrictionEquivalences_of_innerAnodyne hY sY hin)

/-- A discrete fibration of discretely fibrant Segal spaces which is surjective on objects and
trivial on edges relative to the ends gives a trivial fibration of vertices. -/
theorem rlp_levelVerticesMap (hF : IsDiscreteFibration F) (hX : X.IsDiscretelyFibrant)
    (hY : Y.IsDiscretelyFibrant) (sX : X.IsSegalSpace) (sY : Y.IsSegalSpace)
    (h₀ : Function.Surjective ((F.app (op ⦋0⦌)).app (op ⦋0⦌)))
    (h₁ : (MorphismProperty.monomorphisms SSet.{u}).rlp
      (relativeRestriction F (∂Δ[1] : SSet.Subcomplex Δ[1]).ι)) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp (levelVerticesMap F) := by
  let V' := Y.levelVertices
  rw [SSet.rlp_monomorphisms]
  intro K' L' _ hc
  obtain ⟨b⟩ := hc
  refine ⟨fun {u v} sq ↦ ?_⟩
  match b with
  | 0 =>
    obtain ⟨x, hx⟩ := h₀ (SSet.yonedaEquiv (X := V') v : V' _⦋0⦌)
    refine CommSq.HasLift.mk' ⟨SSet.yonedaEquiv.symm x, SSet.boundary.hom_ext₀, ?_⟩
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    exact hx
  | n + 1 =>
    obtain ⟨l, h, h'⟩ := exists_lift_of_rlp_relativeRestriction
      (rlp_relativeRestriction_boundary hF hX hY sX sY h₁ n) u v sq.w
    exact CommSq.HasLift.mk' ⟨l, h, h'⟩

end Canon.SimplicialSpace
