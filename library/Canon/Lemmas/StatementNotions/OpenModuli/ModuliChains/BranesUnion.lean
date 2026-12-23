/-
Disjoint unions of open surfaces along a map of branes.
-/
import Canon.Lemmas.ChainFactorization.ChangeOfBranes.Chains
import Canon.Lemmas.StatementNotions.OpenModuli.ModuliChains.Branes
import Canon.Lemmas.StatementNotions.OpenModuli.ModuliChains.Permutations
import Canon.Lemmas.StatementNotions.OpenModuli.OrientedFunctor

/-!
# Disjoint unions of open surfaces along a map of branes

The functor of chains that a map of sets of branes gives respects disjoint unions.

## Main definitions

* `StatementNotions.OpenModuli.ModuliChains.mapBranesMonoidal`: the functor as a symmetric monoidal
  functor.
-/

open CategoryTheory ChainFactorization Function Simplicial

universe u

noncomputable section

namespace StatementNotions.OpenModuli

variable {L L' : Type u} {f : L → L'} {d : ℤ} {n : ℕ}

namespace SurfaceFamily

variable {α α' β β' : OpenClosedBoundary L}

/-- A family of surfaces with `f` applied to its D-branes. -/
def mapBranes (X : SurfaceFamily α β n) {s t : Fin α.numOpen → L'} {s' t' : Fin β.numOpen → L'}
    (h : s = f ∘ α.src ∧ t = f ∘ α.tgt) (h' : s' = f ∘ β.src ∧ t' = f ∘ β.tgt) :
    SurfaceFamily ⟨α.numClosed, α.numOpen, s, t⟩ ⟨β.numClosed, β.numOpen, s', t'⟩ n where
  numClosed_in := X.numClosed_in
  numClosed_out := X.numClosed_out
  carrier := X.carrier
  J := X.J
  isComplexFamily := X.isComplexFamily
  incoming := X.incoming
  isCollar_incoming := X.isCollar_incoming
  tendsto_incoming := X.tendsto_incoming
  incoming_ne := X.incoming_ne
  outgoing := X.outgoing
  isCollar_outgoing := X.isCollar_outgoing
  tendsto_outgoing := X.tendsto_outgoing
  outgoing_ne := X.outgoing_ne
  radius_le_radius := X.radius_le_radius
  isCompact_core := X.isCompact_core
  nonempty_freeBoundary := X.nonempty_freeBoundary
  label := f ∘ X.label
  isLocallyConstant_label := X.isLocallyConstant_label.comp f
  label_incoming i b z x hx := by
    rw [comp_apply, X.label_incoming i b z x hx, apply_ite f, h.1, h.2]
    rfl
  label_outgoing j b z x hx := by
    rw [comp_apply, X.label_outgoing j b z x hx, apply_ite f, h'.1, h'.2]
    rfl

variable {s t : Fin α.numOpen → L'} {s' t' : Fin β.numOpen → L'}
  (h : s = f ∘ α.src ∧ t = f ∘ α.tgt) (h' : s' = f ∘ β.src ∧ t' = f ∘ β.tgt)

theorem IsIso.mapBranes {X Y : SurfaceFamily α β n} {φ} (hφ : X.IsIso Y φ) :
    (X.mapBranes h h').IsIso (Y.mapBranes h h') φ where
  isSmoothEmbedding := ⟨hφ.1.1, hφ.1.2.1, fun b x y hy => congrArg f (hφ.1.2.2 b x y hy)⟩
  surjective := hφ.surjective
  holomorphic := hφ.holomorphic
  incoming := hφ.incoming
  outgoing := hφ.outgoing

theorem IsEmbedding.mapBranes {X : SurfaceFamily α β n} {Y : SurfaceFamily α' β' n} {φ}
    (hφ : X.IsEmbedding Y φ) {u v : Fin α'.numOpen → L'} {u' v' : Fin β'.numOpen → L'}
    (k : u = f ∘ α'.src ∧ v = f ∘ α'.tgt) (k' : u' = f ∘ β'.src ∧ v' = f ∘ β'.tgt) :
    (X.mapBranes h h').IsEmbedding (Y.mapBranes k k') φ :=
  ⟨⟨hφ.1.1, hφ.1.2.1, fun b x y hy => congrArg f (hφ.1.2.2 b x y hy)⟩, hφ.2⟩

theorem append_branes {s t : Fin α.numOpen → L'} {u v : Fin β.numOpen → L'}
    (h : s = f ∘ α.src ∧ t = f ∘ α.tgt) (k : u = f ∘ β.src ∧ v = f ∘ β.tgt) :
    Fin.append s u = f ∘ (α.union β).src ∧ Fin.append t v = f ∘ (α.union β).tgt := by
  obtain ⟨rfl, rfl⟩ := h
  obtain ⟨rfl, rfl⟩ := k
  exact ⟨funext (BoundaryIso.unionMapBranes f α β).src_eq |>.symm,
    funext (BoundaryIso.unionMapBranes f α β).tgt_eq |>.symm⟩

theorem IsUnion.mapBranes {X : SurfaceFamily α β n} {Y : SurfaceFamily α' β' n}
    {Z : SurfaceFamily (α.union α') (β.union β') n} {i j} (H : X.IsUnion Y Z i j)
    {u v : Fin α'.numOpen → L'} {u' v' : Fin β'.numOpen → L'}
    (k : u = f ∘ α'.src ∧ v = f ∘ α'.tgt) (k' : u' = f ∘ β'.src ∧ v' = f ∘ β'.tgt) :
    (X.mapBranes h h').IsUnion (Y.mapBranes k k')
      (Z.mapBranes (append_branes h k) (append_branes h' k')) i j :=
  ⟨H.1.mapBranes h h' _ _, H.2.1.mapBranes k k' _ _, H.2.2⟩

end SurfaceFamily

/-- The boundary type `α` with other D-branes. -/
abbrev OpenBoundary.withBranes (α : OpenBoundary L) (s t : Fin α.1.numOpen → L') :
    OpenBoundary L' := ⟨⟨α.1.numClosed, α.1.numOpen, s, t⟩, α.2⟩

section Classes

variable {α β α' β' : OpenBoundary L} {s t : Fin α.1.numOpen → L'} {s' t' : Fin β.1.numOpen → L'}
  (h : s = f ∘ α.1.src ∧ t = f ∘ α.1.tgt) (h' : s' = f ∘ β.1.src ∧ t' = f ∘ β.1.tgt)

/-- An oriented family with `f` applied to its D-branes. -/
def mapFamily {c : SimplexCategory} (x : (surfaceSystem L).Family α β c) :
    (surfaceSystem L').Family (α.withBranes s t) (β.withBranes s' t') c :=
  ⟨SurfaceFamily.mapBranes x.1 h h', x.2⟩

theorem mapFamily_iso {c : SimplexCategory} {x y : (surfaceSystem L).Family α β c}
    (hxy : (surfaceSystem L).iso _ _ _ x y) :
    (surfaceSystem L').iso _ _ _ (mapFamily h h' x) (mapFamily h h' y) := by
  obtain ⟨φ, hφ, ho⟩ := hxy
  exact ⟨φ, hφ.mapBranes h h', ho⟩

/-- The class of an oriented family with `f` applied to its D-branes. -/
def classMap (a : ((surfaceSystem L).hom α β).simplices _⦋n⦌) :
    ((surfaceSystem L').hom (α.withBranes s t) (β.withBranes s' t')).simplices _⦋n⦌ :=
  (surfaceSystem L').cls (mapFamily h h' (surjInv (surfaceSystem L).cls_surjective a))

theorem classMap_cls (x : (surfaceSystem L).Family α β ⦋n⦌) :
    classMap h h' ((surfaceSystem L).cls x) = (surfaceSystem L').cls (mapFamily h h' x) :=
  (surfaceSystem L').cls_eq_cls.2 (mapFamily_iso h h' ((surfaceSystem L).cls_eq_cls.1
    (surjInv_eq (surfaceSystem L).cls_surjective _)))

variable (α β) in
/-- The map of moduli spaces that a map of D-branes gives. -/
def branesHom : ((surfaceCategory L).hom α β).Hom
    ((surfaceCategory L').hom (α.withBranes s t) (β.withBranes s' t')) :=
  show ((surfaceSystem L).hom α β).Hom
      ((surfaceSystem L').hom (α.withBranes s t) (β.withBranes s' t')) from
    { toFun := fun _ => classMap h h'
      map_toFun := fun θ a => by
        obtain ⟨x, rfl⟩ := (surfaceSystem L).cls_surjective a
        rw [classMap_cls, (surfaceSystem L).map_cls, (surfaceSystem L').map_cls, classMap_cls]
        rfl
      reverse_toFun := fun n a => by
        obtain ⟨x, rfl⟩ := (surfaceSystem L).cls_surjective a
        rw [classMap_cls, (surfaceSystem L).reverse_cls, (surfaceSystem L').reverse_cls,
          classMap_cls]
        rfl
      degree_toFun := fun n a => by
        obtain ⟨x, rfl⟩ := (surfaceSystem L).cls_surjective a
        rw [classMap_cls, (surfaceSystem L).degree_cls, (surfaceSystem L').degree_cls]
        rfl }

variable {u v : Fin α'.1.numOpen → L'} {u' v' : Fin β'.1.numOpen → L'}
  (k : u = f ∘ α'.1.src ∧ v = f ∘ α'.1.tgt) (k' : u' = f ∘ β'.1.src ∧ v' = f ∘ β'.1.tgt)

theorem mapFamily_isUnion {c : SimplexCategory} {x : (surfaceSystem L).Family α β c}
    {y : (surfaceSystem L).Family α' β' c} {z} (hz : (surfaceSystem L).IsUnion x y z) :
    (surfaceSystem L').IsUnion (α := α.withBranes s t) (α' := β.withBranes s' t')
      (β := α'.withBranes u v) (β' := β'.withBranes u' v') (mapFamily h h' x) (mapFamily k k' y)
      (mapFamily (α := α.union α') (β := β.union β') (SurfaceFamily.append_branes h k)
        (SurfaceFamily.append_branes h' k') z) := by
  obtain ⟨i, j, hz, ho⟩ := hz
  exact ⟨i, j, hz.mapBranes h h' k k', ho⟩

theorem classMap_union (a : ((surfaceSystem L).hom α β).simplices _⦋n⦌)
    (b : ((surfaceSystem L).hom α' β').simplices _⦋n⦌) :
    classMap (α := α.union α') (β := β.union β') (SurfaceFamily.append_branes h k)
        (SurfaceFamily.append_branes h' k') (((surfaceSystem L).union α β α' β').toFun n a b) =
      ((surfaceSystem L').union (α.withBranes s t) (β.withBranes s' t') (α'.withBranes u v)
        (β'.withBranes u' v')).toFun n (classMap h h' a) (classMap k k' b) := by
  obtain ⟨x, rfl⟩ := (surfaceSystem L).cls_surjective a
  obtain ⟨y, rfl⟩ := (surfaceSystem L).cls_surjective b
  obtain ⟨z, hz⟩ := (surfaceSystem L).exists_isUnion x y
  rw [(surfaceSystem L).union_cls hz, classMap_cls h h', classMap_cls k k']
  exact (classMap_cls (α := α.union α') (β := β.union β') _ _ z).trans
    ((surfaceSystem L').union_cls (mapFamily_isUnion h h' k k' hz)).symm

end Classes

namespace SurfaceChains

open OrientedSimplicialSet

variable {K : Type u} [CommRing K] {α α' β β' : OpenBoundary L} {e : ℤ}

theorem line_mapBranes_eq (x : TwistedSimplex (det K d α β) n e) {o : x.1.toOpen.DetOrientation}
    {r : K} (h : x.line = r • o.power K d) : (TwistedSimplex.mapBranes f x).line =
      r • PairOrientation.power K d (o.pull _ (x.1.mapsTo_branesMap f)
        (x.1.bijective_branesMap f)) :=
  (TwistedSimplex.line_mapBranes f _).trans
    (PairOrientation.pull_smul_power (x.1.bijective_branesMap f) h)

theorem classMap_oriented (x : OrientedFamily α β n) :
    classMap (f := f) (α := α) (β := β) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ x.cls =
      OrientedFamily.cls (α := α.mapBranes f) (β := β.mapBranes f)
        ⟨x.1.mapBranes f, x.2.pull _ (x.1.mapsTo_branesMap f) (x.1.bijective_branesMap f)⟩ := by
  refine (classMap_cls _ _ _).trans ((surfaceSystem L').cls_eq_cls.2 ?_).symm
  exact ⟨fun _ x => x, .refl _, x.1.branesMap f, fun _ => rfl, x.1.mapsTo_branesMap f,
    x.1.bijective_branesMap f, rfl⟩

/-- In terms of classes of oriented families a map of D-branes acts by `branesHom`. -/
theorem equiv_mapBranes_surfaceChain (x : TwistedSimplex (det K d α β) n e) :
    equiv K d (α.mapBranes f) (β.mapBranes f) (mapBranes f (surfaceChain x)) =
      (branesHom (f := f) α β ⟨rfl, rfl⟩ ⟨rfl, rfl⟩).mapChains K d
        (equiv K d α β (surfaceChain x)) := by
  obtain ⟨o, r, h⟩ := x.exists_line_eq
  rw [mapBranes_surfaceChain, equiv_surfaceChain, equiv_surfaceChain, TwistedSimplex.toChain_eq h,
    map_smul, Hom.mapChains_chain]
  refine (TwistedSimplex.toChain_eq (x := TwistedSimplex.mapBranes f x)
    (line_mapBranes_eq x h)).trans (congrArg _ (congrArg _ ?_))
  exact (classMap_oriented ⟨x.1, o⟩).symm

theorem equiv_mapBranes (x : SurfaceChains (det K d α β)) :
    equiv K d (α.mapBranes f) (β.mapBranes f) (mapBranes f x) =
      (branesHom (f := f) α β ⟨rfl, rfl⟩ ⟨rfl, rfl⟩).mapChains K d (equiv K d α β x) :=
  LinearMap.congr_fun (f := (equiv K d (α.mapBranes f) (β.mapBranes f)).toLinearMap ∘ₗ
    mapBranes f) (g := (branesHom (f := f) α β ⟨rfl, rfl⟩ ⟨rfl, rfl⟩).mapChains K d ∘ₗ
      (equiv K d α β).toLinearMap) (hom_ext fun x => equiv_mapBranes_surfaceChain x) x

section Branes

variable {s t : Fin α.1.numOpen → L'} {s' t' : Fin β.1.numOpen → L'}
  (h : s = f ∘ α.1.src ∧ t = f ∘ α.1.tgt) (h' : s' = f ∘ β.1.src ∧ t' = f ∘ β.1.tgt)

/-- A chain with the images of its D-branes under `f`, which are given in some form. -/
def branesTo : SurfaceChains (det K d α β) →ₗ[K]
    SurfaceChains (det K d (α.withBranes s t) (β.withBranes s' t')) :=
  (equiv K d (α.withBranes s t) (β.withBranes s' t')).symm.toLinearMap ∘ₗ
    (branesHom α β h h').mapChains K d ∘ₗ (equiv K d α β).toLinearMap

theorem equiv_branesTo (x : SurfaceChains (det K d α β)) :
    equiv K d (α.withBranes s t) (β.withBranes s' t') (branesTo h h' x) =
      (branesHom α β h h').mapChains K d (equiv K d α β x) :=
  (equiv K d (α.withBranes s t) (β.withBranes s' t')).apply_symm_apply _

theorem mapBranes_eq_branesTo (x : SurfaceChains (det K d α β)) :
    mapBranes f x = branesTo (f := f) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ x :=
  (equiv K d (α.mapBranes f) (β.mapBranes f)).injective
    ((equiv_mapBranes x).trans (equiv_branesTo (f := f) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ x).symm)

theorem comp_branesTo {s₁ t₁ : Fin α.1.numOpen → L'} {s₁' t₁' : Fin β.1.numOpen → L'}
    (h₁ : s₁ = f ∘ α.1.src ∧ t₁ = f ∘ α.1.tgt) (h₁' : s₁' = f ∘ β.1.src ∧ t₁' = f ∘ β.1.tgt)
    (e : BoundaryIso (α.withBranes s t).1 (α.withBranes s₁ t₁).1)
    (e' : BoundaryIso (β.withBranes s' t').1 (β.withBranes s₁' t₁').1)
    (he : e.intervals = .refl _) (he' : e'.intervals = .refl _) (x : SurfaceChains (det K d α β)) :
    comp K d (α.withBranes s t) (β.withBranes s' t') (β.withBranes s₁' t₁') (strips K d e')
        (branesTo h h' x) =
      comp K d (α.withBranes s t) (α.withBranes s₁ t₁) (β.withBranes s₁' t₁') (branesTo h₁ h₁' x)
        (strips K d e) := by
  obtain ⟨rfl, rfl⟩ := h
  obtain ⟨rfl, rfl⟩ := h'
  obtain ⟨rfl, rfl⟩ := h₁
  obtain ⟨rfl, rfl⟩ := h₁'
  obtain rfl : e = .refl _ := BoundaryIso.ext_apply
    (fun c => absurd (c.2.trans_eq α.2) (Nat.not_lt_zero _)) fun o => by rw [he]; rfl
  obtain rfl : e' = .refl _ := BoundaryIso.ext_apply
    (fun c => absurd (c.2.trans_eq β.2) (Nat.not_lt_zero _)) fun o => by rw [he']; rfl
  rw [strips_refl_comp, comp_strips_refl]

variable {u v : Fin α'.1.numOpen → L'} {u' v' : Fin β'.1.numOpen → L'}
  (k : u = f ∘ α'.1.src ∧ v = f ∘ α'.1.tgt) (k' : u' = f ∘ β'.1.src ∧ v' = f ∘ β'.1.tgt)

theorem cross_branesHom (a : ((surfaceCategory L).hom α β).Chains K d)
    (b : ((surfaceCategory L).hom α' β').Chains K d) :
    ((surfaceCategory L').union (α.withBranes s t) (β.withBranes s' t') (α'.withBranes u v)
      (β'.withBranes u' v')).cross K d ((branesHom α β h h').mapChains K d a)
        ((branesHom α' β' k k').mapChains K d b) =
      (branesHom (α.union α') (β.union β') (SurfaceFamily.append_branes h k)
        (SurfaceFamily.append_branes h' k')).mapChains K d
          (((surfaceCategory L).union α β α' β').cross K d a b) :=
  (OrientedCategory.Hom.mapChains_cross _ _ _ _ _ (fun _ => classMap_union h h' k k') _ _).symm

theorem heq_of_equiv {ξ ξ' η η' : OpenBoundary L'} (hξ : ξ = ξ') (hη : η = η')
    {x : SurfaceChains (det K d ξ η)} {y : SurfaceChains (det K d ξ' η')}
    (h : HEq (equiv K d ξ η x) (equiv K d ξ' η' y)) : HEq x y := by
  subst hξ hη
  exact heq_of_eq ((equiv K d ξ η).injective (eq_of_heq h))

theorem union_branesTo (x : SurfaceChains (det K d α β)) (y : SurfaceChains (det K d α' β')) :
    union K d (α.withBranes s t) (β.withBranes s' t') (α'.withBranes u v) (β'.withBranes u' v')
        (branesTo h h' x) (branesTo k k' y) =
      branesTo (α := α.union α') (β := β.union β') (SurfaceFamily.append_branes h k)
        (SurfaceFamily.append_branes h' k') (union K d α β α' β' x y) := by
  have h₁ := equiv_union (K := K) (d := d) (α := α.withBranes s t) (α' := β.withBranes s' t')
    (β := α'.withBranes u v) (β' := β'.withBranes u' v') (branesTo h h' x) (branesTo k k' y)
  have h₂ := equiv_branesTo (K := K) (d := d) (α := α.union α') (β := β.union β')
    (SurfaceFamily.append_branes h k) (SurfaceFamily.append_branes h' k') (union K d α β α' β' x y)
  have h₃ := congrArg ((branesHom (α.union α') (β.union β') (SurfaceFamily.append_branes h k)
    (SurfaceFamily.append_branes h' k')).mapChains K d) (equiv_union (K := K) (d := d) (α := α)
      (α' := β) (β := α') (β' := β') x y)
  rw [equiv_branesTo h h' x, equiv_branesTo k k' y] at h₁
  have h₄ := (h₁.trans (cross_branesHom h h' k k' _ _)).trans (h₂.trans h₃).symm
  have hα : (α.withBranes s t).union (α'.withBranes u v) =
    (α.union α').withBranes (Fin.append s u) (Fin.append t v) := rfl
  have hβ : (β.withBranes s' t').union (β'.withBranes u' v') =
    (β.union β').withBranes (Fin.append s' u') (Fin.append t' v') := rfl
  exact eq_of_heq (heq_of_equiv hα hβ (heq_of_eq h₄))

end Branes

/-- A map of D-branes respects disjoint unions. -/
theorem comp_union_mapBranes (x : SurfaceChains (det K d α β)) (y : SurfaceChains (det K d α' β')) :
    comp K d ((α.mapBranes f).union (α'.mapBranes f)) ((β.mapBranes f).union (β'.mapBranes f))
        ((β.union β').mapBranes f) (strips K d (.unionMapBranes f β.1 β'.1))
        (union K d _ _ _ _ (mapBranes f x) (mapBranes f y)) =
      comp K d ((α.mapBranes f).union (α'.mapBranes f)) ((α.union α').mapBranes f)
        ((β.union β').mapBranes f) (mapBranes f (union K d α β α' β' x y))
        (strips K d (.unionMapBranes f α.1 α'.1)) := by
  have h₁ := union_branesTo (K := K) (d := d) (f := f) (α := α) (β := β) (α' := α') (β' := β')
    ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ x y
  have h₂ := mapBranes_eq_branesTo (f := f) x
  have h₃ := mapBranes_eq_branesTo (f := f) y
  have h₄ := mapBranes_eq_branesTo (f := f) (α := α.union α') (β := β.union β')
    (union K d α β α' β' x y)
  have h₅ := comp_branesTo (K := K) (d := d) (f := f) (α := α.union α') (β := β.union β')
    (SurfaceFamily.append_branes ⟨rfl, rfl⟩ ⟨rfl, rfl⟩)
    (SurfaceFamily.append_branes ⟨rfl, rfl⟩ ⟨rfl, rfl⟩) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
    (.unionMapBranes f α.1 α'.1) (.unionMapBranes f β.1 β'.1) rfl rfl (union K d α β α' β' x y)
  have h₆ := congrArg₂ (fun a b => union K d (α.mapBranes f) (β.mapBranes f) (α'.mapBranes f)
    (β'.mapBranes f) a b) h₂ h₃
  have h₇ := congrArg (comp K d ((α.mapBranes f).union (α'.mapBranes f))
    ((β.mapBranes f).union (β'.mapBranes f)) ((β.union β').mapBranes f)
      (strips K d (.unionMapBranes f β.1 β'.1))) (h₆.trans h₁)
  have h₈ := h₇.trans h₅
  have h₉ := congrArg (fun a => comp K d ((α.mapBranes f).union (α'.mapBranes f))
    ((α.union α').mapBranes f) ((β.union β').mapBranes f) a
      (strips K d (.unionMapBranes f α.1 α'.1))) h₄
  exact h₈.trans h₉.symm

end SurfaceChains

open DGSymmetricMonoidalCategory

namespace ModuliChains

variable {K : Type u} [Field K] [CharZero K] (f : L → L')

/-- The union of two boundary types with other D-branes is their union with other D-branes. -/
def branesUnion (X Y : ModuliChains K d L) :
    tensorObj (R := K) ((mapBranes f).obj X) ((mapBranes f).obj Y) ≅
      (mapBranes f).obj (tensorObj (R := K) X Y) :=
  stripsIso (.unionMapBranes f X.boundary.1 Y.boundary.1)

theorem mapBranes_strips {X Y : ModuliChains K d L} (e : BoundaryIso X.boundary.1 Y.boundary.1) :
    (mapBranes f).map (stripsIso e).hom =
      (stripsIso (X := (mapBranes f).obj X) (Y := (mapBranes f).obj Y) (e.mapBranes f)).hom :=
  SurfaceChains.mapBranes_strips f e

theorem braiding_branesUnion (X Y : ModuliChains K d L) :
    (braiding (R := K) ((mapBranes f).obj X) ((mapBranes f).obj Y)).hom ≫
        (branesUnion f Y X).hom =
      (branesUnion f X Y).hom ≫ (mapBranes f).map (braiding (R := K) X Y).hom := by
  have h₁ := mapBranes_strips (K := K) (d := d) f (X := tensorObj (R := K) X Y)
    (Y := tensorObj (R := K) Y X) (.swap X.boundary.1 Y.boundary.1)
  have h₂ := strips_comp (K := K) (d := d)
    (X := tensorObj (R := K) ((mapBranes f).obj X) ((mapBranes f).obj Y))
    (Y := tensorObj (R := K) ((mapBranes f).obj Y) ((mapBranes f).obj X))
    (Z := (mapBranes f).obj (tensorObj (R := K) Y X)) (.swap _ _)
    (.unionMapBranes f Y.boundary.1 X.boundary.1)
  have h₃ := strips_comp (K := K) (d := d)
    (X := tensorObj (R := K) ((mapBranes f).obj X) ((mapBranes f).obj Y))
    (Y := (mapBranes f).obj (tensorObj (R := K) X Y))
    (Z := (mapBranes f).obj (tensorObj (R := K) Y X))
    (.unionMapBranes f X.boundary.1 Y.boundary.1) (.mapBranes f (.swap X.boundary.1 Y.boundary.1))
  have h₄ : (BoundaryIso.swap (mapBoundary f X.boundary.1) (mapBoundary f Y.boundary.1)).trans
      (.unionMapBranes f Y.boundary.1 X.boundary.1) = (BoundaryIso.unionMapBranes f X.boundary.1
        Y.boundary.1).trans (.mapBranes f (.swap X.boundary.1 Y.boundary.1)) :=
    BoundaryIso.ext_apply (fun _ => rfl) fun _ => rfl
  exact (h₂.trans (congrArg (fun e => (stripsIso (K := K) (d := d)
    (X := tensorObj (R := K) ((mapBranes f).obj X) ((mapBranes f).obj Y))
    (Y := (mapBranes f).obj (tensorObj (R := K) Y X)) e).hom) h₄)).trans
      (h₃.symm.trans (congrArg (_ ≫ ·) h₁.symm))

theorem tensorHom_eqToHom {X X' Y Y' : ModuliChains K d L} (h : X = X') (h' : Y = Y') :
    tensorHom (R := K) (eqToHom h) (eqToHom h') =
      eqToHom (congrArg₂ (tensorObj (R := K)) h h') := by
  subst h h'
  exact tensorHom_id (R := K) X Y

theorem associator_branesUnion (X Y Z : ModuliChains K d L) :
    tensorHom (R := K) (branesUnion f X Y).hom (𝟙 ((mapBranes f).obj Z)) ≫
        (branesUnion f (tensorObj (R := K) X Y) Z).hom ≫
          (mapBranes f).map (associator (R := K) X Y Z).hom =
      (associator (R := K) ((mapBranes f).obj X) ((mapBranes f).obj Y) ((mapBranes f).obj Z)).hom ≫
        tensorHom (R := K) (𝟙 ((mapBranes f).obj X)) (branesUnion f Y Z).hom ≫
          (branesUnion f X (tensorObj (R := K) Y Z)).hom := by
  choose h h' using fun X Y : ModuliChains K d L => stripsIso_eq_eqToHom
    (X := tensorObj (R := K) ((mapBranes f).obj X) ((mapBranes f).obj Y))
    (Y := (mapBranes f).obj (tensorObj (R := K) X Y))
    (.unionMapBranes f X.boundary.1 Y.boundary.1) (fun _ => rfl) fun _ => rfl
  have h' (X Y) : (branesUnion f X Y).hom = eqToHom (h X Y) := h' X Y
  rw [h', h', h', h', StrictDGSymmetricMonoidalCategory.associator_eq,
    StrictDGSymmetricMonoidalCategory.associator_eq, eqToHom_map, ← eqToHom_refl _ rfl,
    ← eqToHom_refl _ rfl, tensorHom_eqToHom, tensorHom_eqToHom]
  simp only [eqToHom_trans]

end ModuliChains

/-- A map of D-branes as a symmetric monoidal functor. -/
def ModuliChains.mapBranesMonoidal {K : Type u} [Field K] [CharZero K] (f : L → L') :
    DGSymmetricMonoidalFunctor K (ModuliChains K d L) (ModuliChains K d L') where
  toFunctor := ModuliChains.mapBranes f
  map_add := map_add (SurfaceChains.mapBranes f)
  map_smul := map_smul (SurfaceChains.mapBranes f)
  map_mem h := SurfaceChains.mapBranes_mem f h
  map_d x := (SurfaceChains.boundary_mapBranes f x).symm
  μ X Y := (ModuliChains.branesUnion f X Y).hom
  μ_mem _ _ := ⟨SurfaceChains.strips_mem _, SurfaceChains.boundary_strips _⟩
  μ_natural f g := SurfaceChains.comp_union_mapBranes f g
  associativity := ModuliChains.associator_branesUnion f
  symmetry := ModuliChains.braiding_branesUnion f

end StatementNotions.OpenModuli

end
