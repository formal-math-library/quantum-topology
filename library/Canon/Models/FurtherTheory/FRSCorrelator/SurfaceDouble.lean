/-
The double and the connecting manifold of a world sheet as quotients of its orientation bundle.
-/
import Canon.Lemmas.FurtherTheory.FRSCorrelator.SourceQuotient
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.OrientationCover.Smooth
import Canon.Lemmas.Manifold.SmoothDomain

/-!
# Doubles and connecting manifolds of surfaces that need not be orientable

The orientation bundle `Or(S)` of a compact surface `S` is the space of its points with an
orientation of the tangent space there; it does not ask for an orientation of `S`.  The double of
`S` is the quotient of `Or(S)` that identifies the two orientations over each boundary point, and
the connecting manifold is the quotient of the product of the double and `[-1, 1]` by the
involution that reverses orientations and turns the interval round.  The double and the connecting
manifold of an oriented world sheet are those of its surface.

## Main definitions

* `FurtherTheory.FRSCorrelator.IsSurfaceDouble E p`: the map `p` makes `E` the double of `S`.
* `FurtherTheory.FRSCorrelator.IsSurfaceFilling W p q`: the map `q` makes `W` the connecting
  manifold of `S`.

## Main results

* `FurtherTheory.FRSCorrelator.isHomeomorph_sheetPoint`: an orientation of the surface splits the
  bundle.
* `FurtherTheory.FRSCorrelator.exists_isSurfaceDouble`,
  `FurtherTheory.FRSCorrelator.exists_isSurfaceFilling`: the case of an oriented world sheet.
-/

open Set Manifold CategoryTheory MonoidalCategory DefectTQFT.FRS
open Manifold.TwistedIBundle Module
open scoped ContDiff Manifold Topology

noncomputable section

universe w v u

namespace FurtherTheory.FRSCorrelator

section Surface

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) 1 S]

/-- The map `p` makes the closed oriented surface `E` the double `Or(S)/~` of the surface `S`,
which need not be orientable: it is a quotient map from the orientation bundle that identifies
`(x, o)` with `(x, -o)` for `x` on the boundary, and no other points, and inside `S` the orientation
of `E` at the class of `(x, o)` is `o`. -/
structure IsSurfaceDouble (E : BordismB.ClosedOrientedManifold 2)
    (p : Cover (𝓡∂ 2) S → E.carrier) : Prop where
  isQuotientMap : Topology.IsQuotientMap p
  eq_iff : ∀ ξ η, p ξ = p η ↔ η = ξ ∨ η = Cover.deck ξ ∧ Cover.proj ξ ∈ (𝓡∂ 2).boundary S
  preservesAt : ∀ ξ, Cover.proj ξ ∈ (𝓡∂ 2).interior S →
    Cover.orientation.PreservesAt E.orientation p ξ

/-- The map `q` makes the 3-manifold `W` the connecting manifold `(E × [-1, 1])/~` of the surface
`S` with the double `E`: it is a quotient map that identifies the points `([x, o], t)` and
`([x, -o], -t)`, and no others, and at `t = 1` it is the double, as the outgoing end of `W`. -/
structure IsSurfaceFilling {E₀ E : BordismB.ClosedOrientedManifold 2} (W : BordismB E₀ E)
    (p : Cover (𝓡∂ 2) S → E.carrier) (q : E.carrier × Icc (-1 : ℝ) 1 → W.carrier) : Prop where
  isQuotientMap : Topology.IsQuotientMap q
  eq_iff : ∀ ξ η t u, q (p ξ, t) = q (p η, u) ↔
    p η = p ξ ∧ u = t ∨ p η = p (Cover.deck ξ) ∧ (u : ℝ) = -t
  apply_one : ∀ s, q (s, ⟨1, by norm_num⟩) = W.outEnd s

end Surface

section Split

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) 1 S] (o : Manifold.Orientation (𝓡∂ 2) S)

/-- The point of the orientation bundle over `x` on the sheet of the orientation `o`, or on the
other sheet. -/
def sheetPoint (p : S × Bool) : Cover (𝓡∂ 2) S :=
  if p.2 then Cover.mk p.1 (o.toFun p.1) else Cover.deck (Cover.mk p.1 (o.toFun p.1))

theorem proj_sheetPoint (p : S × Bool) : Cover.proj (sheetPoint o p) = p.1 := by
  unfold sheetPoint
  split_ifs <;> rfl

theorem deck_sheetPoint (x : S) (b : Bool) :
    Cover.deck (sheetPoint o (x, b)) = sheetPoint o (x, !b) := by
  cases b <;> simp [sheetPoint, Cover.deck_deck]

/-- An orientation of the surface splits its orientation bundle in two copies of the surface. -/
theorem isHomeomorph_sheetPoint [CompactSpace S] [T2Space S] : IsHomeomorph (sheetPoint o) := by
  have hs : Continuous fun x => (Cover.mk x (o.toFun x) : Cover (𝓡∂ 2) S) :=
    Cover.continuous_mk_orientation o
  refine isHomeomorph_iff_continuous_bijective.2 ⟨continuous_prod_of_discrete_right.2 fun b => ?_,
    fun p q h => ?_, fun ξ => ?_⟩
  · cases b
    · exact Cover.continuous_deck.comp hs
    · exact hs
  · obtain ⟨x, b⟩ := p
    obtain ⟨y, c⟩ := q
    have hx : x = y := by simpa only [proj_sheetPoint] using congrArg Cover.proj h
    subst hx
    by_contra hne
    have hb : c = !b := by
      cases b <;> cases c <;> simp at hne ⊢
    exact Cover.deck_ne _ ((deck_sheetPoint o x b).trans (hb ▸ h.symm))
  · rcases Cover.eq_or_eq_deck_of_proj_eq (ξ := sheetPoint o (Cover.proj ξ, true)) (η := ξ)
      (proj_sheetPoint o (Cover.proj ξ, true)).symm with h | h
    · exact ⟨_, h.symm⟩
    · exact ⟨_, (deck_sheetPoint o _ _).symm.trans h.symm⟩

end Split

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  {A : C} [MonObj A] {X : WorldSheet k A} (D : Double X)

/-- The lift of a point of the sheet above, or below, to the height of the double. -/
theorem exists_incl_eq (p : X.carrier × Bool) :
    ∃ s, D.incl s = (p.1, (if p.2 then 1 else -1) * √(D.height p.1)) := by
  have h : ((p.1, (if p.2 then 1 else -1) * √(D.height p.1)) : X.carrier × ℝ) ∈ range D.incl := by
    rw [D.range_incl, mem_ofPred_eq, mul_pow, Real.sq_sqrt (D.isBoundaryDefining.nonneg _)]
    cases p.2 <;> simp
  exact h

/-- Over the sheet the projection of the double is as oriented as the orientation bundle. -/
theorem preservesAt_proj_sheetPoint {S : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) 1 S]
    (o : Manifold.Orientation (𝓡∂ 2) S) (p : S × Bool) :
    Cover.orientation.PreservesAt (if p.2 then o else -o) Cover.proj (sheetPoint o p) := by
  refine ⟨LinearEquiv.refl ℝ _, fun v => ?_, (Orientation.reindex_finCongr_self _ _).trans ?_⟩
  · exact (congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] _ => L v) (Cover.mfderiv_proj _)).symm
  · refine (DFunLike.congr_fun (_root_.Orientation.map_refl (R := ℝ)
      (M := EuclideanSpace ℝ (Fin 2)) _) _).trans ?_
    obtain ⟨x, b⟩ := p
    cases b <;> rfl

/-- A continuous map to the double over the projection of the orientation bundle preserves
orientation at a point inside the surface, when it goes to the sheet of its orientation. -/
theorem preservesAt_of_sheet {p : Cover (𝓡∂ 2) X.carrier → D.surface.surface.carrier}
    (hp : Continuous p) (hpr : ∀ ξ, (D.incl (p ξ)).1 = Cover.proj ξ) {x : X.carrier × Bool}
    (hx : D.incl (p (sheetPoint X.orientation x)) = (x.1, (if x.2 then 1 else -1) * √(D.height x.1)))
    (hi : x.1 ∈ (𝓡∂ 2).interior X.carrier) :
    Cover.orientation.PreservesAt D.surface.surface.orientation p (sheetPoint X.orientation x) := by
  have h0 : 0 < √(D.height x.1) := Real.sqrt_pos.2
    ((D.isBoundaryDefining.nonneg _).lt_of_ne' fun h =>
      (𝓡∂ 2).disjoint_interior_boundary.le_bot ⟨hi, (D.isBoundaryDefining.eq_zero_iff _).1 h⟩)
  have hπ : D.surface.surface.orientation.PreservesAt (if x.2 then X.orientation else -X.orientation)
      (fun y => (D.incl y).1) (p (sheetPoint X.orientation x)) := by
    obtain ⟨x, b⟩ := x
    cases b
    · exact D.lower_orientation _ (by rw [hx]; simpa using h0)
    · exact D.upper_orientation _ (by rw [hx]; simpa using h0)
  have hsm : ContMDiff (𝓡 2) (𝓡∂ 2) ∞ fun y => (D.incl y).1 := contMDiff_fst.comp D.contMDiff_incl
  have hpr' : (fun y => (D.incl y).1) ∘ p = Cover.proj := funext hpr
  refine hπ.of_comp_left (hpr' ▸ preservesAt_proj_sheetPoint X.orientation x)
    (hsm.mdifferentiableAt (by simp)) ?_
  obtain ⟨A, hA, -⟩ := hπ
  obtain ⟨Φ, hΦ, hΦp⟩ := isLocalDiffeomorphAt_of_bijective_mfderiv (n := ∞) (by simp)
    (BoundarylessManifold.isInteriorPoint' (I := 𝓡 2) (p (sheetPoint X.orientation x)))
    (Filter.Eventually.of_forall fun y => hsm y) (by rw [← funext hA]; exact A.bijective)
  have hev : p =ᶠ[𝓝 (sheetPoint X.orientation x)] Φ.symm ∘ Cover.proj := by
    filter_upwards [hp.continuousAt.preimage_mem_nhds (Φ.open_source.mem_nhds hΦ)] with η hη
    exact (Φ.left_inv hη).symm.trans (congrArg Φ.symm ((hΦp hη).symm.trans (hpr η)))
  have ht : Cover.proj (sheetPoint X.orientation x) ∈ Φ.target :=
    ((hΦp hΦ).symm.trans (hpr _)) ▸ Φ.map_source hΦ
  exact (((Φ.contMDiffOn_invFun.contMDiffAt (Φ.open_target.mem_nhds ht)).comp _
    (Cover.contMDiff_proj _)).congr_of_eventuallyEq hev).mdifferentiableAt (by simp)

/-- **The double of an oriented world sheet is that of its surface.** -/
theorem exists_isSurfaceDouble :
    ∃ p : Cover (𝓡∂ 2) X.carrier → D.surface.surface.carrier,
      IsSurfaceDouble D.surface.surface p ∧
      (∀ ξ, (D.incl (p ξ)).1 = Cover.proj ξ) ∧
      ∀ ξ, D.incl (p (Cover.deck ξ)) = ((D.incl (p ξ)).1, -(D.incl (p ξ)).2) := by
  choose g hg using exists_incl_eq D
  let f := (isHomeomorph_sheetPoint X.orientation).homeomorph
  have hsq : ∀ x, √(D.height x) = 0 ↔ x ∈ (𝓡∂ 2).boundary X.carrier := fun x => by
    rw [Real.sqrt_eq_zero (D.isBoundaryDefining.nonneg x), D.isBoundaryDefining.eq_zero_iff]
  have hgc : Continuous g := by
    refine (D.incl.continuous.isClosedEmbedding D.injective_incl).isInducing.continuous_iff.2 ?_
    rw [show D.incl ∘ g = fun p : X.carrier × Bool =>
      (p.1, (if p.2 then 1 else -1) * √(D.height p.1)) from funext hg]
    exact continuous_fst.prodMk
      (((continuous_of_discreteTopology (f := fun b : Bool => if b then (1 : ℝ) else -1)).comp
        continuous_snd).mul
          (Real.continuous_sqrt.comp (D.isBoundaryDefining.contMDiff.continuous.comp continuous_fst)))
  have hgs : ∀ s, g ((D.incl s).1, decide (0 < (D.incl s).2)) = s := fun s => by
    refine D.injective_incl ((hg _).trans (Prod.ext rfl ?_))
    simp only [← incl_sq, Real.sqrt_sq_eq_abs]
    rcases lt_or_ge 0 (D.incl s).2 with h | h
    · simp [h, abs_of_pos h]
    · simp [not_lt.2 h, abs_of_nonpos h]
  have hgeq : ∀ x b c, g (x, b) = g (x, c) ↔ b = c ∨ x ∈ (𝓡∂ 2).boundary X.carrier :=
      fun x b c => by
    rw [← D.injective_incl.eq_iff, hg, hg, ← hsq]
    generalize √(D.height x) = r
    cases b <;> cases c <;> simp [eq_comm (a := -r)] <;> constructor <;> intro h <;> linarith
  have hfs : ∀ ξ, Cover.proj ξ = (f.symm ξ).1 := fun ξ => by
    conv_lhs => rw [← f.apply_symm_apply ξ]
    exact proj_sheetPoint X.orientation (f.symm ξ)
  have hfd : ∀ ξ, f.symm (Cover.deck ξ) = ((f.symm ξ).1, !(f.symm ξ).2) := fun ξ => by
    refine f.symm_apply_eq.2 (Eq.trans ?_ (deck_sheetPoint X.orientation _ _))
    exact congrArg Cover.deck (f.apply_symm_apply ξ).symm
  have hp : Continuous (g ∘ f.symm) := hgc.comp f.symm.continuous
  refine ⟨g ∘ f.symm, ⟨?_, fun ξ η => ?_, fun ξ hξ => ?_⟩, fun ξ => ?_, fun ξ => ?_⟩
  · exact (hgc.isClosedMap.isQuotientMap hgc fun s => ⟨_, hgs s⟩).comp f.symm.isQuotientMap
  · rw [hfs]
    have hη : ∀ ζ, η = ζ ↔ f.symm η = f.symm ζ := fun ζ => f.symm.injective.eq_iff.symm
    rw [hη, hη, hfd, Function.comp_apply, Function.comp_apply]
    obtain ⟨x, b⟩ := f.symm ξ
    obtain ⟨y, c⟩ := f.symm η
    constructor
    · intro h
      have hx : x = y := by simpa only [hg] using congrArg (fun s => (D.incl s).1) h
      subst hx
      rcases (hgeq x b c).1 h with h | hx
      · exact Or.inl (by rw [h])
      · cases b <;> cases c <;> simp [hx]
    · rintro (h | ⟨h, hx⟩) <;> cases h
      · rfl
      · exact (hgeq x b _).2 (Or.inr hx)
  · obtain ⟨x, rfl⟩ := f.surjective ξ
    have hfx : f.symm (sheetPoint X.orientation x) = x := f.symm_apply_apply x
    exact preservesAt_of_sheet D hp (fun ξ => by rw [hfs, Function.comp_apply, hg])
      (by rw [Function.comp_apply, hfx, hg]) (proj_sheetPoint X.orientation x ▸ hξ)
  · rw [hfs, Function.comp_apply, hg]
  · simp only [Function.comp_apply, hfd, hg]
    cases (f.symm ξ).2 <;> simp

/-- **The connecting manifold of an oriented world sheet is that of its surface.** -/
theorem exists_isSurfaceFilling [RightRigidCategory C]
    {W : BordismB (DGGPR.DecoratedSurface.empty (C := C)).surface D.surface.surface}
    {e : W.carrier → X.carrier × ℝ} (he : D.IsConnectingManifold W e) :
    ∃ (p : Cover (𝓡∂ 2) X.carrier → D.surface.surface.carrier)
      (q : D.surface.surface.carrier × Icc (-1 : ℝ) 1 → W.carrier),
      IsSurfaceDouble D.surface.surface p ∧ IsSurfaceFilling W p q ∧
        ∀ s, (e (q (s, ⟨0, by norm_num⟩))).2 = 0 := by
  obtain ⟨p, hp, -, hdeck⟩ := exists_isSurfaceDouble D
  obtain ⟨q, hq, hqq, hout, hmid⟩ := exists_isQuotientMap D he
  refine ⟨p, q, hp, ⟨hq, fun ξ η t u => ?_, hout⟩, hmid⟩
  rw [hqq, Prod.ext_iff, ← hdeck, D.injective_incl.eq_iff]

end FurtherTheory.FRSCorrelator

end
