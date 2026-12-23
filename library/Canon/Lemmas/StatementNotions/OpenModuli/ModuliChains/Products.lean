/-
Boundaries and products of chains on moduli spaces of surfaces.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.ModuliChains.Classes
import Canon.Lemmas.StatementNotions.OpenModuli.ModuliChains.PowerProducts

/-!
# Boundaries and products of chains on moduli spaces of surfaces

The products of chains on moduli spaces of surfaces exist and are unique.  The boundary map and the
products agree with those of the chains on classes of families.

## Main results

* `StatementNotions.OpenModuli.SurfaceChains.equiv_boundary`: the boundary map is that of classes.
* `StatementNotions.OpenModuli.isProductMap_iff`: products of chains are those of classes.
-/

open CategoryTheory Simplicial ChainFactorization ChainFactorization.EilenbergZilber Function

universe u

noncomputable section

namespace StatementNotions.OpenModuli

open OrientedSimplicialSet TwistedSimplex SurfaceChains

variable {L : Type u} {α α' β β' γ γ' : OpenBoundary L} {K : Type u} [CommRing K] {d e e' : ℤ}
  {n : ℕ}

theorem boundary_equiv (x : TwistedSimplex (det K d α β) n e) :
    OrientedSimplicialSet.boundary K d _ (equiv K d α β (surfaceChain x)) =
      equiv K d α β (SurfaceChains.faceSum ⟨n, e, x⟩) := by
  obtain ⟨o, r, h⟩ := x.exists_line_eq
  rw [equiv_surfaceChain, toChain_eq h, map_smul, boundary_chain]
  cases n with
  | zero => exact (smul_zero r).trans (map_zero _).symm
  | succ n =>
    rw [OrientedSimplicialSet.faceSum, SurfaceChains.faceSum, map_sum, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => by
      rw [map_smul, equiv_surfaceChain, toChain_comap _ h, OrientedFamily.δ_cls, smul_comm]

theorem SurfaceChains.equiv_boundary (x : SurfaceChains (det K d α β)) :
    equiv K d α β (SurfaceChains.boundary (det K d α β) x) =
      OrientedSimplicialSet.boundary K d _ (equiv K d α β x) :=
  LinearMap.congr_fun (f := (equiv K d α β).toLinearMap ∘ₗ SurfaceChains.boundary (det K d α β))
    (g := OrientedSimplicialSet.boundary K d _ ∘ₗ (equiv K d α β).toLinearMap)
    (hom_ext fun x => (congrArg _ (boundary_surfaceChain x)).trans (boundary_equiv x).symm) x

theorem map_cls_left {p q : ℕ} (S : Finset ℕ) (x : OrientedFamily α β p) :
    ((surfaceCategory L).hom α β).simplices.map (gop (p + q) p (EZ.lv S) (EZ.lv_mono S)).op x.cls =
      OrientedFamily.cls ⟨x.1.comap (pathVertex p S), x.2.comap (pathVertex p S)⟩ :=
  OrientedFamily.map_cls _ x

theorem map_cls_right {p q : ℕ} (S : Finset ℕ) (x : OrientedFamily α β q) :
    ((surfaceCategory L).hom α β).simplices.map
        (gop (p + q) q (fun k => k - EZ.lv S k) (EZ.bmono S)).op x.cls =
      OrientedFamily.cls ⟨x.1.comap (pathVertex q (Finset.range (p + q) \ S)),
        x.2.comap (pathVertex q (Finset.range (p + q) \ S))⟩ := by
  refine (OrientedFamily.map_cls _ x).trans (congrArg (fun θ => OrientedFamily.cls
    ⟨x.1.comap θ, x.2.comap θ⟩) (funext fun k => Fin.ext ?_))
  exact congrArg (min · q) (Nat.sub_eq_of_eq_add
    (EZ.lv_compl S k.1 (show k.1 ≤ p + q from Nat.le_of_lt_succ k.2)).symm)

/-- A way of joining two simplices with sections to one is compatible with a pairing of classes. -/
def IsCompatible
    (P : OrientedPairing ((surfaceCategory L).hom α α') ((surfaceCategory L).hom β β')
      ((surfaceCategory L).hom γ γ'))
    (R : ∀ {n : ℕ} {e e' : ℤ}, TwistedSimplex (det K d α α') n e →
      TwistedSimplex (det K d β β') n e' → TwistedSimplex (det K d γ γ') n (e + e') → Prop) :
    Prop :=
  (∀ {n e e'} (x : TwistedSimplex (det K d α α') n e) (y : TwistedSimplex (det K d β β') n e'),
    ∃ z, R x y z) ∧
  ∀ {n e e'} {x : TwistedSimplex (det K d α α') n e} {y : TwistedSimplex (det K d β β') n e'} {z},
    R x y z → ∀ {o : x.1.toOpen.DetOrientation} {o' : y.1.toOpen.DetOrientation} {r r' : K},
      x.line = r • o.power K d → y.line = r' • o'.power K d → ∃ o'' : z.1.toOpen.DetOrientation,
        z.line = (r * r') • o''.power K d ∧ P.toFun n (OrientedFamily.cls ⟨x.1, o⟩)
          (OrientedFamily.cls ⟨y.1, o'⟩) = OrientedFamily.cls ⟨z.1, o''⟩

namespace IsCompatible

variable {P : OrientedPairing ((surfaceCategory L).hom α α') ((surfaceCategory L).hom β β')
    ((surfaceCategory L).hom γ γ')}
  {R : ∀ {n : ℕ} {e e' : ℤ}, TwistedSimplex (det K d α α') n e →
    TwistedSimplex (det K d β β') n e' → TwistedSimplex (det K d γ γ') n (e + e') → Prop}
  (hR : IsCompatible P R)

include hR

theorem cross_toChain {p q : ℕ} (x : TwistedSimplex (det K d α α') p e)
    (y : TwistedSimplex (det K d β β') q e')
    (z : Finset ℕ → TwistedSimplex (det K d γ γ') (p + q) (e + e'))
    (h : ∀ S ∈ (Finset.range (p + q)).powersetCard p, R (x.comap (pathVertex p S))
      (y.comap (pathVertex q (Finset.range (p + q) \ S))) (z S)) :
    P.cross K d x.toChain y.toChain = (((e * q).negOnePow : ℤ) : K) •
      ∑ S ∈ (Finset.range (p + q)).powersetCard p, (EZ.sgn p S : K) • (z S).toChain := by
  obtain ⟨o, r, hr⟩ := x.exists_line_eq
  obtain ⟨o', r', hr'⟩ := y.exists_line_eq
  have key : ∀ S ∈ (Finset.range (p + q)).powersetCard p, (z S).toChain =
      (r * r') • chain K d (P.term (p + q) (OrientedFamily.cls ⟨x.1, o⟩)
        (OrientedFamily.cls ⟨y.1, o'⟩) S) := fun S hS => by
    obtain ⟨o'', hz, ho⟩ := hR.2 (h S hS) (line_comap _ hr) (line_comap _ hr')
    rw [toChain_eq hz, ← ho, OrientedPairing.term, map_cls_left, map_cls_right]
    rfl
  rw [toChain_eq hr, toChain_eq hr', map_smul, map_smul, LinearMap.smul_apply, smul_smul,
    mul_comm r', OrientedPairing.cross_chain, OrientedPairing.shuffle, OrientedFamily.degree_cls,
    (Finset.sum_congr rfl fun S hS => by rw [key S hS, smul_comm] :
      ∑ S ∈ (Finset.range (p + q)).powersetCard p, (EZ.sgn p S : K) • (z S).toChain = _),
    ← Finset.smul_sum, smul_comm]
  by_cases he : e = d * x.1.degree
  · exact congrArg (fun k : ℤ => (((k * q).negOnePow : ℤ) : K) • _) he.symm
  · rw [eq_zero_of_ne hr he, zero_mul, zero_smul, smul_zero, smul_zero]

theorem isProductMap_iff {f : SurfaceChains (det K d α α') →ₗ[K] SurfaceChains (det K d β β') →ₗ[K]
    SurfaceChains (det K d γ γ')} : IsProductMap R f ↔
      ∀ x y, equiv K d γ γ' (f x y) = P.cross K d (equiv K d α α' x) (equiv K d β β' y) := by
  have key : ∀ {p q : ℕ} {e e'} (x : TwistedSimplex (det K d α α') p e)
      (y : TwistedSimplex (det K d β β') q e')
      (z : Finset ℕ → TwistedSimplex (det K d γ γ') (p + q) _),
      (∀ S ∈ (Finset.range (p + q)).powersetCard p, R (x.comap (pathVertex p S))
        (y.comap (pathVertex q (Finset.range (p + q) \ S))) (z S)) →
      P.cross K d (equiv K d α α' (surfaceChain x)) (equiv K d β β' (surfaceChain y)) =
        equiv K d γ γ' ((((e * q).negOnePow : ℤ) : K) • ∑ S ∈ (Finset.range (p + q)).powersetCard p,
            (EZ.sgn p S : K) • surfaceChain (z S)) := fun {p q} _ _ x y z h => by
    rw [equiv_surfaceChain, equiv_surfaceChain, hR.cross_toChain x y z h, map_smul, map_sum]
    exact congrArg _ (Finset.sum_congr rfl fun S _ => by rw [map_smul, equiv_surfaceChain])
  refine ⟨fun h x y => ?_, fun h p q e e' x y z hz => (equiv K d γ γ').injective ?_⟩
  · refine LinearMap.congr_fun (LinearMap.congr_fun (f := f.compr₂ (equiv K d γ γ').toLinearMap)
      (g := (P.cross K d).compl₁₂ (equiv K d α α').toLinearMap (equiv K d β β').toLinearMap)
      (hom_ext_ofOriented fun {p} x => hom_ext_ofOriented fun {q} y => ?_) x) y
    choose z hz using fun S : Finset ℕ => hR.1 ((ofOriented x).comap (pathVertex (n := p + q) p S))
      ((ofOriented y).comap (pathVertex q (Finset.range (p + q) \ S)))
    exact (congrArg _ (h (ofOriented x) (ofOriented y) z fun S _ => hz S)).trans
      (key _ _ z fun S _ => hz S).symm
  · rw [h, key x y z hz]

theorem existsUnique_isProductMap : ∃! f : SurfaceChains (det K d α α') →ₗ[K]
    SurfaceChains (det K d β β') →ₗ[K] SurfaceChains (det K d γ γ'), IsProductMap R f :=
  ⟨((P.cross K d).compl₁₂ (equiv K d α α').toLinearMap (equiv K d β β').toLinearMap).compr₂
    (equiv K d γ γ').symm.toLinearMap,
    hR.isProductMap_iff.2 fun _ _ => LinearEquiv.apply_symm_apply _ _,
    fun _ h => LinearMap.ext₂ fun x y =>
      (LinearEquiv.eq_symm_apply _).2 (hR.isProductMap_iff.1 h x y)⟩

end IsCompatible

section Gluing

variable {α α' α'' β β' β'' : OpenBoundary L} {e'' : ℤ}

/-- The section of `z` is the product of the sections of `x` and the later piece `y`: they are
multiples of powers of glued orientations. -/
def TwistedSimplex.Glues (x : TwistedSimplex (det K d α β) n e)
    (y : TwistedSimplex (det K d α' β') n e') (z : TwistedSimplex (det K d α'' β'') n e'')
    (i : ExtendedSimplex n → x.1.carrier → z.1.carrier)
    (j : ExtendedSimplex n → y.1.carrier → z.1.carrier) : Prop :=
  ∃ (o : x.1.toOpen.DetOrientation) (o' : y.1.toOpen.DetOrientation)
    (o'' : z.1.toOpen.DetOrientation) (r r' : K), SurfaceFamily.IsGlued i j o o' o'' ∧
      x.line = r • o.power K d ∧ y.line = r' • o'.power K d ∧ z.line = (r' * r) • o''.power K d

theorem exists_glues (x : TwistedSimplex (det K d α β) n e)
    (y : TwistedSimplex (det K d α' β') n e')
    {Z : OpenClosedFamily α''.1 β''.1 n} {i : ExtendedSimplex n → x.1.carrier → Z.carrier}
    {j : ExtendedSimplex n → y.1.carrier → Z.carrier}
    (h : SurfaceFamily.IsPieces (X := x.1.toOpen) (Y := y.1.toOpen) (Z := Z.toOpen) i j)
    (he : e'' = e' + e) :
    ∃ u : (detSystem K d α''.1 β''.1).obj (.op Z.simplex) e'', Glues x y ⟨Z, u⟩ i j := by
  obtain ⟨o, r, hr⟩ := x.exists_line_eq
  obtain ⟨o', r', hr'⟩ := y.exists_line_eq
  obtain ⟨o'', H⟩ := h.exists_isGlued o o'
  have hz : e'' ≠ d * Z.degree → r' * r = 0 := fun hz => by
    by_cases hx : e = d * x.1.degree
    · rw [eq_zero_of_ne hr' fun hy => hz (by
        rw [he, hx, hy, add_comm, ← mul_add, ← x.1.degree_toOpen, ← y.1.degree_toOpen,
          ← Z.degree_toOpen, h.degree_eq (x.1.toOpen.detEquiv o) (y.1.toOpen.detEquiv o')]),
        zero_mul]
    · rw [eq_zero_of_ne hr hx, mul_zero]
  let u : Z.detSections K d e'' := ⟨Z.relativeEquiv.symm ((r' * r) • o''.power K d), fun h =>
    (congrArg Z.relativeEquiv.symm ((congrArg (· • o''.power K d) (hz h)).trans
      (zero_smul K _))).trans Z.relativeEquiv.symm.map_zero⟩
  exact ⟨u, o, o', o'', r, r', H, hr, hr', Z.relativeEquiv.apply_symm_apply _⟩

theorem exists_line_eq_of_glues {x : TwistedSimplex (det K d α β) n e}
    {y : TwistedSimplex (det K d α' β') n e'} {z : TwistedSimplex (det K d α'' β'') n e''}
    {i : ExtendedSimplex n → x.1.carrier → z.1.carrier}
    {j : ExtendedSimplex n → y.1.carrier → z.1.carrier} (h : Glues x y z i j)
    {o : x.1.toOpen.DetOrientation} {o' : y.1.toOpen.DetOrientation} {r r' : K}
    (hr : x.line = r • o.power K d) (hr' : y.line = r' • o'.power K d) :
    ∃ o'' : z.1.toOpen.DetOrientation, SurfaceFamily.IsGlued i j o o' o'' ∧
      z.line = (r' * r) • o''.power K d := by
  obtain ⟨p, p', q, s, s', ⟨f, g, hf, hg, H⟩, hs, hs', hz⟩ := h
  obtain ⟨_, _, ⟨b⟩, ⟨c⟩⟩ := exists_bases x.1.toOpen.nonempty_res.some
  obtain ⟨_, _, ⟨b'⟩, ⟨c'⟩⟩ := exists_bases y.1.toOpen.nonempty_res.some
  obtain ⟨o'', H, h⟩ := H.exists_smul_power_eq (eq_or_eq_neg o p) (eq_or_eq_neg o' p') b c b' c'
    (hs.symm.trans hr) (hs'.symm.trans hr')
  exact ⟨o'', ⟨f, g, hf, hg, H⟩, hz.trans h⟩

theorem TwistedSimplex.IsGlued.glues {x : TwistedSimplex (det K d α β) n e}
    {y : TwistedSimplex (det K d α' β') n e'} {z : TwistedSimplex (det K d α'' β'') n e''} {i j}
    (h : IsGlued x y z i j) : Glues x y z i j := by
  obtain ⟨o, r, hr⟩ := x.exists_line_eq
  obtain ⟨o', r', hr'⟩ := y.exists_line_eq
  cases h with
  | composite h hz =>
    obtain ⟨o'', H⟩ := (OpenClosedFamily.isComposite_toOpen_iff.2 h).isPieces.exists_isGlued o o'
    exact ⟨o, o', o'', r, r', H, hr, hr',
      (congrArg _ hz.symm).trans (h.relativeEquiv_lineEquiv H hr hr')⟩
  | union h hz =>
    obtain ⟨o'', H⟩ := (OpenClosedFamily.isUnion_toOpen_iff.2 h).isPieces.exists_isGlued o o'
    exact ⟨o, o', o'', r, r', H, hr, hr',
      (congrArg _ hz.symm).trans (h.relativeEquiv_lineEquiv H hr hr')⟩

/-- Over composites the isomorphism of determinant lines gives these products. -/
theorem isGlued_composite_iff {x : TwistedSimplex (det K d α β) n e}
    {y : TwistedSimplex (det K d β β') n e'} {z : TwistedSimplex (det K d α β') n e''} {i j}
    (h : OpenClosedFamily.IsComposite x.1 y.1 z.1 i j) : IsGlued x y z i j ↔ Glues x y z i j := by
  refine ⟨IsGlued.glues, fun H => ?_⟩
  obtain ⟨o, r, hr⟩ := x.exists_line_eq
  obtain ⟨o', r', hr'⟩ := y.exists_line_eq
  obtain ⟨o'', H, hz⟩ := exists_line_eq_of_glues H hr hr'
  exact .composite h
    (z.1.relativeEquiv.injective ((h.relativeEquiv_lineEquiv H hr hr').trans hz.symm))

/-- Over disjoint unions it gives them too. -/
theorem isGlued_union_iff {x : TwistedSimplex (det K d α β) n e}
    {y : TwistedSimplex (det K d α' β') n e'}
    {z : TwistedSimplex (det K d (α'.union α) (β'.union β)) n e''} {i j}
    (h : OpenClosedFamily.IsUnion y.1 x.1 z.1 j i) : IsGlued x y z i j ↔ Glues x y z i j := by
  refine ⟨IsGlued.glues, fun H => ?_⟩
  obtain ⟨o, r, hr⟩ := x.exists_line_eq
  obtain ⟨o', r', hr'⟩ := y.exists_line_eq
  obtain ⟨o'', H, hz⟩ := exists_line_eq_of_glues H hr hr'
  exact .union h (z.1.relativeEquiv.injective ((h.relativeEquiv_lineEquiv H hr hr').trans hz.symm))

end Gluing

theorem isCompatible_isComposite (α β γ : OpenBoundary L) :
    IsCompatible (K := K) (d := d) ((surfaceCategory L).comp α β γ) IsComposite := by
  refine ⟨fun y x => ?_, fun {n e e' y x z} ⟨i, j, h, hz⟩ o' o r' r hy hx => ?_⟩
  · obtain ⟨Z, i, j, h⟩ := SurfaceFamily.exists_isComposite x.1.toOpen y.1.toOpen
    obtain ⟨u, hu⟩ := exists_glues (Z := Z.toOpenClosed) x y h.isPieces rfl
    have h' : OpenClosedFamily.IsComposite x.1 y.1 Z.toOpenClosed i j :=
      OpenClosedFamily.isComposite_toOpen_iff.1 h
    exact ⟨⟨Z.toOpenClosed, u⟩, i, j, h', (isGlued_composite_iff h').2 hu⟩
  · exact (exists_line_eq_of_glues hz.glues hx hy).imp fun _ H =>
      ⟨H.2, OrientedFamily.comp_cls h H.1⟩

theorem isCompatible_isUnion (α α' β β' : OpenBoundary L) :
    IsCompatible (K := K) (d := d) ((surfaceCategory L).union α α' β β') IsUnion := by
  refine ⟨fun x y => ?_, fun {n e e' x y z} ⟨i, j, h, hz⟩ o o' r r' hx hy => ?_⟩
  · obtain ⟨Z, i, j, h⟩ := SurfaceFamily.exists_isUnion x.1.toOpen y.1.toOpen
    obtain ⟨u, hu⟩ := exists_glues (α'' := α.union β) (β'' := α'.union β')
      (Z := Z.toOpenClosed) y x h.isPieces rfl
    have h' : OpenClosedFamily.IsUnion x.1 y.1
        (Z.toOpenClosed (α := α.union β) (β := α'.union β')) i j :=
      OpenClosedFamily.isUnion_toOpen_iff.1 h
    exact ⟨⟨_, u⟩, i, j, h', (isGlued_union_iff h').2 hu⟩
  · exact (exists_line_eq_of_glues hz.glues hy hx).imp fun _ H =>
      ⟨H.2, OrientedFamily.union_cls h H.1⟩

variable (K d) in
theorem existsUnique_isProductMap_isComposite (α β γ : OpenBoundary L) :
    ∃! f : SurfaceChains (det K d β γ) →ₗ[K] SurfaceChains (det K d α β) →ₗ[K]
      SurfaceChains (det K d α γ), IsProductMap IsComposite f :=
  (isCompatible_isComposite α β γ).existsUnique_isProductMap

variable (K d) in
theorem existsUnique_isProductMap_isUnion (α α' β β' : OpenBoundary L) :
    ∃! f : SurfaceChains (det K d α α') →ₗ[K] SurfaceChains (det K d β β') →ₗ[K]
      SurfaceChains (det K d (α.union β) (α'.union β')), IsProductMap IsUnion f :=
  (isCompatible_isUnion α α' β β').existsUnique_isProductMap

theorem isStrip_iff {x : TwistedSimplex (det K d α β) n 0} {f : BoundaryIso α.1 β.1}
    (b : Module.Basis (Fin 0) ℤ
      (AlgebraicTopology.relativeCohomology ℤ _ ℤ x.1.toOpen.outgoingPart 0))
    (c : Module.Basis (Fin 0) ℤ
      (AlgebraicTopology.relativeCohomology ℤ _ ℤ x.1.toOpen.outgoingPart 1)) :
    x.IsStrip f ↔ OpenClosedFamily.IsStrip f x.1 ∧ x.line.1 0 0 b c = 1 :=
  and_congr_right' (OpenClosedFamily.isOne_iff b c)

/-- Families of thinnest strips have the section `1`. -/
theorem exists_isStrip_mk {f : BoundaryIso α.1 β.1} {X : OpenClosedFamily α.1 β.1 n}
    (h : SurfaceFamily.IsStrip f X.toOpen) :
    ∃ s, IsStrip f (⟨X, s⟩ : TwistedSimplex (det K d α β) n 0) := by
  obtain ⟨b, c, ho⟩ := Orientation.isOne_toPair.2 h.isOne_one
  have hX : X.degree = 0 := X.degree_toOpen.symm.trans
    ((SurfaceFamily.detOrientationTheory L).degree_isStrip h)
  let x : TwistedSimplex (det K d α β) n 0 := ⟨X, (⟨X.relativeEquiv.symm (h.one.toPair.power K d),
    fun hd => absurd (by rw [hX, mul_zero]) hd⟩ : X.detSections K d 0)⟩
  have hx : x.line = h.one.toPair.power K d := X.relativeEquiv.apply_symm_apply _
  exact ⟨x.2, (isStrip_iff (x := x) b c).2 ⟨h, (congrArg (fun p => p.1 0 0 b c) hx).trans
    ((congrArg (fun u : ℤˣ => (u ^ d) • (1 : K)) ho).trans (by rw [one_zpow, one_smul]))⟩⟩

variable (K d) in
theorem exists_isStrip (n : ℕ) (f : BoundaryIso α.1 β.1) :
    ∃ x : TwistedSimplex (det K d α β) n 0, x.IsStrip f :=
  let ⟨X, h⟩ := SurfaceFamily.exists_isStrip n f α.2
  ⟨⟨X.toOpenClosed, _⟩, (exists_isStrip_mk h).choose_spec⟩

theorem TwistedSimplex.IsStrip.toChain_eq {x : TwistedSimplex (det K d α β) n 0}
    {f : BoundaryIso α.1 β.1} (h : x.IsStrip f) :
    x.toChain = chain K d ((surfaceCategory L).strip n f) := by
  have hx := h
  have h : SurfaceFamily.IsStrip f x.1.toOpen := h.1
  have e : (surfaceCategory L).strip n f = OrientedFamily.cls ⟨x.1, h.one.toPair⟩ :=
    (surfaceSystem L).strip_eq ⟨h, rfl⟩
  obtain ⟨b, c, ho⟩ := Orientation.isOne_toPair.2 h.isOne_one
  have hx' : x.line = (1 : K) • h.one.toPair.power K d := by
    refine linePower.ext_apply b c (((isStrip_iff b c).1 hx).2.trans (Eq.symm ?_))
    exact (one_mul _).trans ((congrArg (fun u : ℤˣ => (u ^ d) • (1 : K)) ho).trans
      (by rw [one_zpow, one_smul]))
  rw [e, TwistedSimplex.toChain_eq hx', one_smul]

variable (K d) in
/-- All thinnest strips are one chain. -/
theorem existsUnique_isStrip (f : BoundaryIso α.1 β.1) : ∃! v : SurfaceChains (det K d α β),
    ∃ x : TwistedSimplex (det K d α β) 0 0, x.IsStrip f ∧ surfaceChain x = v := by
  obtain ⟨x, hx⟩ := exists_isStrip K d 0 f
  refine ⟨_, ⟨x, hx, rfl⟩, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  exact (equiv K d α β).injective (by
    rw [equiv_surfaceChain, equiv_surfaceChain, hx.toChain_eq, hy.toChain_eq])

end StatementNotions.OpenModuli
