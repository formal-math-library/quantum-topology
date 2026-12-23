/-
The side of a slice disc and a solution is silent.
-/
import Canon.Lemmas.TopologicalTheories.CG.Assembly.Coefficients
import Canon.Lemmas.TopologicalTheories.CG.PieceP.CompletionPart
import Canon.Lemmas.TopologicalTheories.CG.PieceP.DiscComplement
import Canon.Lemmas.TopologicalTheories.CG.PieceP.DiscTower
import Canon.Lemmas.TopologicalTheories.CG.PieceP.PieceBoundary
import Canon.Lemmas.TopologicalTheories.CG.PieceP.SilentPiece
import Canon.Lemmas.TopologicalTheories.CG.PieceP.SlicePart
import Canon.Lemmas.TopologicalTheories.CG.PieceP.SpherePlane
import Canon.Lemmas.TopologicalTheories.CG.PieceP.TurnLift
import Canon.Lemmas.TopologicalTheories.CG.PieceP.TurnValue

/-!
# The side of a slice disc and a solution is silent

Over the trace of a filling with a slice disc and a solution, the completion of the cover of the
degree is silent: the part over the interior of the filling off the disc is a tower over the
complement of the disc, and a lift of as many turns of the handle as there are sheets, in the
sense of the sign, is a loop of degree one which bounds in the completion.

## Main results

* `FarTopology.CG.exists_loop_discComplement`: a loop of degree one off the disc and the
  boundary.
* `FarTopology.CG.exists_discTower_trace`: the tower over the complement of the disc.
* `FarTopology.CG.exists_isSilentPiece_trace`: the polynomial.

This file contains lemmas, the inclusion of the complement of the disc and the cover of a signed
degree.
-/

open Set Metric Topology Function TopManifold TopManifold.SolidTorusGluing CassonGordon
open AlgebraicTopology SingularSimplex SingularHomology Polynomial
open Knot.CassonGordon CategoryTheory
open scoped Manifold Real unitInterval Polynomial

noncomputable section

namespace FarTopology.CG

open Knot
open Knot.CappedTube (Sphere₃)

/-- A cochain that pulls back to another does so through a commuting square. -/
private theorem apply_singularSimplexMap_comp {X₁ X₂ X₃ X₄ E : Type} [TopologicalSpace X₁]
    [TopologicalSpace X₂] [TopologicalSpace X₃] [TopologicalSpace X₄] [TopologicalSpace E]
    {f : C(X₂, X₄)} {g : C(X₁, X₂)} {k : C(X₃, X₄)} {i : C(X₁, X₃)} (h : f.comp g = k.comp i)
    (q : C(E, X₁)) {φ : singularCochain X₄ ℤ 1} {ψ : singularCochain X₃ ℤ 1}
    (hφ : ∀ τ, φ (singularSimplexMap 1 k τ) = ψ τ)
    (τ : (TopCat.toSSet.obj (TopCat.of E)).obj (Opposite.op (SimplexCategory.mk 1))) :
    φ (singularSimplexMap 1 ((f.comp g).comp q) τ) = ψ (singularSimplexMap 1 (i.comp q) τ) := by
  rw [h, ContinuousMap.comp_assoc, Knot.CassonGordon.singularSimplexMap_comp]
  exact hφ _

section Completion

variable {X : Type} [TopologicalSpace X] {S : Set X} {E : Type} [TopologicalSpace E] {q : E → ↥Sᶜ}

/-- A plane in a set lifts to the branch set of a completion over it. -/
theorem exists_branchPlane {x₀ : X} (hx₀ : x₀ ∈ S) {g : ℝ × ℝ → X} (hg : IsEmbedding g)
    (hgr : range g = S \ {x₀}) :
    ∃ g' : ℝ × ℝ → Completion q, IsEmbedding g' ∧
      range g' = Completion.proj ⁻¹' S \ {Completion.ofBranch ⟨x₀, hx₀⟩} := by
  have hgS : ∀ t, g t ∈ S := fun t => (hgr.subset (mem_range_self t)).1
  let g' : ℝ × ℝ → Completion q := fun t => Completion.ofBranch ⟨g t, hgS t⟩
  have hc : Continuous g' := Completion.continuous_iff.2 ⟨hg.continuous, fun W _ => by
    convert isOpen_empty
    exact eq_empty_of_forall_notMem fun t ⟨_, _, h⟩ => Sum.inl_ne_inr h⟩
  refine ⟨g', IsEmbedding.of_comp hc Completion.continuous_proj hg, ext fun v => ⟨?_, ?_⟩⟩
  · rintro ⟨t, rfl⟩
    exact ⟨hgS t, fun h => (hgr.subset (mem_range_self t)).2
      (congrArg Completion.proj h : g t = x₀)⟩
  · rintro ⟨hv, hne⟩
    obtain ⟨t, ht⟩ := hgr.superset ⟨hv, fun h => hne
      ((Completion.eq_ofBranch_of_proj_mem hv).trans (congrArg _ (Subtype.ext h)))⟩
    exact ⟨t, (congrArg Completion.ofBranch (Subtype.ext ht)).trans
      (Completion.eq_ofBranch_of_proj_mem hv).symm⟩

/-- **The part of the completion over an open piece.**  Over a piece that misses `R` the cover
lies off the branch set and off the part over `R`. -/
theorem exists_pieceEmbedding (hS : IsClosed S) {R : Set X} (hR : IsClosed R) (hq : Continuous q)
    {W : Type} [TopologicalSpace W] {j : C(W, ↥Sᶜ)} (hj : IsOpenEmbedding j)
    (hjR : ∀ w, (j w : X) ∉ R) {N : Type} [TopologicalSpace N] {iP : C(N, Completion q)}
    (hiP : range iP = Completion.proj ⁻¹' R) :
    ∃ e₀ : C(↥(q ⁻¹' range j), ↥(range iP ∪ Completion.proj (p := q) ⁻¹' S)ᶜ),
      IsOpenEmbedding e₀ ∧ IsClosed (range iP) ∧ IsClosed (Completion.proj (p := q) ⁻¹' S) ∧
      (∀ v, (∃ w, (j w : X) = Completion.proj (p := q) v.1) → v ∈ range e₀) ∧
      ∀ k : C(E, ↥(Completion.proj (p := q) ⁻¹' S)ᶜ),
        (∀ z, (k z : Completion q) = Completion.ofCover z) →
          (offInclusion iP _).comp e₀ = k.comp (subsetInclusion (q ⁻¹' range j)) := by
  have hι := Completion.isOpenEmbedding_ofCover (p := q) hq
  have hmem : ∀ z : ↥(q ⁻¹' range j),
      Completion.ofCover (p := q) z.1 ∈ (range iP ∪ Completion.proj ⁻¹' S)ᶜ := fun z => by
    obtain ⟨w, hw⟩ := z.2
    rintro (h | h)
    · rw [hiP, mem_preimage, Completion.proj_ofCover, ← hw] at h
      exact hjR w h
    · exact (q z.1).2 h
  have hclosed₁ : IsClosed (range iP) := hiP ▸ hR.preimage Completion.continuous_proj
  have hclosed₂ : IsClosed (Completion.proj (p := q) ⁻¹' S) :=
    hS.preimage Completion.continuous_proj
  have hclosed := hclosed₁.union hclosed₂
  let e₀ : C(↥(q ⁻¹' range j), ↥(range iP ∪ Completion.proj (p := q) ⁻¹' S)ᶜ) :=
    ⟨fun z => ⟨_, hmem z⟩, (hι.continuous.comp continuous_subtype_val).subtype_mk hmem⟩
  refine ⟨e₀, IsOpenEmbedding.of_comp e₀ hclosed.isOpen_compl.isOpenEmbedding_subtypeVal
      (hι.comp (hj.isOpen_range.preimage hq).isOpenEmbedding_subtypeVal), hclosed₁, hclosed₂,
    fun v ⟨w, hw⟩ => ?_, fun k hk => ContinuousMap.ext fun z => Subtype.ext (hk z.1).symm⟩
  obtain ⟨z, hz⟩ := Completion.exists_ofCover_of_proj_notMem (p := q) (u := v.1)
    (hw ▸ (j w).2)
  refine ⟨⟨z, w, Subtype.ext ?_⟩, Subtype.ext hz⟩
  rw [hw, ← hz]
  rfl

end Completion

/-- The cover of a degree is one of the degree times a unit. -/
def DegreeCover.smulUnit {X : Type} [TopologicalSpace X] {a : singularCochain X ℤ 1} {n : ℕ}
    (C : DegreeCover a n) {ε : ℤ} (hε : IsUnit ε) : DegreeCover (ε • a) n where
  E := C.E
  topE := C.topE
  proj := C.proj
  deck := C.deck ^ ε
  value y := ε * C.value y
  degree := ε • C.degree
  isCoveringMap := C.isCoveringMap
  proj_deck := C.proj_zpow ε
  degree_mem := Submodule.smul_mem _ ε C.degree_mem
  value_deck y := by
    push_cast
    rw [C.value_zpow, mul_add, ← Int.cast_mul ε ε, Int.isUnit_mul_self hε, Int.cast_one]
  degree_eq e := by
    simp only [Pi.smul_apply, smul_eq_mul, C.degree_eq e]
    ring
  isCocycleCover := by
    have hεε : ((ε : ℤ) : ZMod n) * ε = 1 := by
      rw [← Int.cast_mul, Int.isUnit_mul_self hε, Int.cast_one]
    refine ⟨fun e => ?_, fun m ρ g => ?_⟩
    · simp only [Pi.smul_apply, smul_eq_mul, Int.cast_mul, ← mul_add]
      exact congrArg ((ε : ZMod n) * ·) (C.isCocycleCover.edge e)
    · obtain ⟨τ, ⟨hτ, hτv⟩, hu⟩ := C.isCocycleCover.lift m ρ (ε * g)
      refine ⟨τ, ⟨hτ, ?_⟩, fun τ' h => hu τ' ⟨h.1, ?_⟩⟩
      · show ((ε * C.value _ : ℤ) : ZMod n) = g
        rw [Int.cast_mul, show (C.value _ : ZMod n) = ε * g from hτv, ← mul_assoc, hεε, one_mul]
      · rw [← h.2, Int.cast_mul, ← mul_assoc, hεε, one_mul]

/-- **The tower of a signed degree.**  Over a piece with a loop of degree a unit the tower reads
that unit times the degree of the cover. -/
theorem exists_signedTower {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {W₁ X : Type}
    [TopologicalSpace W₁] [PathConnectedSpace W₁] [T2Space W₁] [TopologicalSpace X]
    {aS : singularCochain X ℤ 1} {n : ℕ} [NeZero n]
    (hW : ∀ x : W₁, ∃ (C : Set F), Convex ℝ C ∧ ∃ Φ : OpenPartialHomeomorph W₁ C, x ∈ Φ.source)
    {j : C(W₁, X)} (hj : IsOpenEmbedding j) (haS : aS ∈ singularCocyclesB ℤ X ℤ 1) {ε : ℤ}
    (hε : IsUnit ε) {w : W₁} (γ : Path w w) (hγ : ε * aS (ofPath (γ.map j.continuous)) = 1)
    (C : DegreeCover aS n) :
    ∃ (E : Type) (_ : TopologicalSpace E) (_ : AddAction ℤ E) (r : C(E, W₁))
      (q₀ : C(E, ↥(C.proj ⁻¹' range j))) (π₁ : C(↥(C.proj ⁻¹' range j), W₁)) (bd : E → ℤ),
      IsAddQuotientCoveringMap r ℤ ∧ PathConnectedSpace E ∧ LocallyPathConnectedSpace E ∧
      LocallyPathConnectedSpace ↥(C.proj ⁻¹' range j) ∧ T2Space ↥(C.proj ⁻¹' range j) ∧
      IsLocalHomeomorph q₀ ∧ Surjective q₀ ∧
      (∀ e e', q₀ e = q₀ e' ↔ ∃ k : ℤ, ((n : ℤ) * k) +ᵥ e = e') ∧
      IsCoveringMap π₁ ∧ IsClosedMap π₁ ∧ (∀ x, (π₁ ⁻¹' {x}).Finite) ∧
      (∀ τ, bd (toMap τ (stdSimplex.vertex 0)) +
          ε * C.degree (singularSimplexMap 1 ((subsetInclusion (C.proj ⁻¹' range j)).comp q₀) τ) =
        bd (toMap τ (stdSimplex.vertex 1))) ∧
      ∀ e, bd ((n : ℤ) +ᵥ e) = 1 + bd e := by
  obtain ⟨E, _, _, r, q₀, π₁, bS, bd, hr, h1, h2, h3, -, -, hq₀, hq₀s, hq₀f, hπ₁, hπ₁c, hπ₁f,
    -, -, hbd, hbdv⟩ :=
    exists_degreeTower hW hj (Submodule.smul_mem _ ε haS) γ hγ (C.smulUnit hε)
  exact ⟨E, _, _, r, q₀, π₁, bd, hr, h1, h2, h3, hπ₁.t2Space, hq₀, hq₀s, hq₀f, hπ₁, hπ₁c, hπ₁f,
    hbd, hbdv⟩

variable {L : Link (𝓡 3) Sphere₃ 1} {T : Tube L} {Q : Type} [TopologicalSpace Q] [CompactSpace Q]
  {e : C(Sphere₃, Q)} {D : Set Q} {aS : singularCochain ↥(traceSphere T e D)ᶜ ℤ 1} {n : ℕ}

omit [CompactSpace Q] in
/-- The filling off the disc and the boundary goes to the complement of the sphere. -/
theorem inlMap_discComplement_notMem (he : IsEmbedding e) (heb : range e = boundary 4 Q)
    (hD : IsSliceDisc D (e '' L.carrier)) (x : ↥(D ∪ boundary 4 Q)ᶜ) :
    inlMap (e ∘ T.circleTubeMap) handleTorus x.1 ∈ (traceSphere T e D)ᶜ :=
  mt (inlMap_mem_traceSphere_iff he heb hD x.1).1 fun h => x.2 (Or.inl h)

/-- The filling off the disc and the boundary, in the complement of the sphere. -/
def discComplementIncl (he : IsEmbedding e) (heb : range e = boundary 4 Q)
    (hD : IsSliceDisc D (e '' L.carrier)) :
    C(↥(D ∪ boundary 4 Q)ᶜ, ↥(traceSphere T e D)ᶜ) :=
  ⟨fun x => ⟨_, inlMap_discComplement_notMem he heb hD x⟩,
    ((inlMap _ _).continuous.comp continuous_subtype_val).subtype_mk _⟩

omit [CompactSpace Q] in
/-- The filling off the disc and the boundary is open in the trace. -/
theorem isOpen_image_discComplement (hQ : IsTopologicalManifold 4 Q) (he : IsEmbedding e)
    (heb : range e = boundary 4 Q) (hD : IsSliceDisc D (e '' L.carrier)) :
    IsOpen (inlMap (e ∘ T.circleTubeMap) handleTorus '' (D ∪ boundary 4 Q)ᶜ) := by
  have hj : IsEmbedding (e ∘ T.circleTubeMap) :=
    he.comp T.isOpenEmbedding_circleTubeMap.isEmbedding
  set l := inlMap (e ∘ T.circleTubeMap) handleTorus
  set r := inrMap (e ∘ T.circleTubeMap) handleTorus
  have hl : IsClosedEmbedding l :=
    isClosedEmbedding_inlMap hQ hj isTopologicalManifold_handle isEmbedding_handleTorus
  have hr : IsClosedEmbedding r :=
    isClosedEmbedding_inrMap hQ hj isTopologicalManifold_handle isEmbedding_handleTorus
  have he' : l '' (D ∪ boundary 4 Q)ᶜ = (l '' (D ∪ boundary 4 Q) ∪ range r)ᶜ := by
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩ (⟨x', hx', h⟩ | ⟨p, hp⟩)
      · exact hx (hl.injective h ▸ hx')
      · obtain ⟨q, -, hq, -⟩ :=
          (inlMap_eq_inrMap_iff hj.injective isEmbedding_handleTorus.injective).1 hp.symm
        exact hx (Or.inr (hq ▸ heb.subset (mem_range_self _)))
    · intro hz
      rcases GluedSpace.exists_inl_or_inr z with ⟨x, rfl⟩ | ⟨p, rfl⟩
      · exact ⟨x, fun h => hz (Or.inl ⟨x, h, rfl⟩), rfl⟩
      · exact absurd (Or.inr ⟨p, rfl⟩) hz
  rw [he']
  exact ((hl.isClosedMap _ (isClosed_discUnion hQ hD)).union hr.isClosed_range).isOpen_compl

omit [CompactSpace Q] in
/-- The inclusion of the filling off the disc and the boundary is an open embedding. -/
theorem isOpenEmbedding_discComplementIncl (hQ : IsTopologicalManifold 4 Q) (he : IsEmbedding e)
    (heb : range e = boundary 4 Q) (hD : IsSliceDisc D (e '' L.carrier)) :
    IsOpenEmbedding (discComplementIncl (T := T) he heb hD) := by
  have hl : IsEmbedding (inlMap (e ∘ T.circleTubeMap) handleTorus) :=
    (isClosedEmbedding_inlMap hQ (he.comp T.isOpenEmbedding_circleTubeMap.isEmbedding)
      isTopologicalManifold_handle isEmbedding_handleTorus).isEmbedding
  refine ⟨IsEmbedding.of_comp (discComplementIncl he heb hD).continuous continuous_subtype_val
    (hl.comp IsEmbedding.subtypeVal), ?_⟩
  convert (isOpen_image_discComplement (T := T) hQ he heb hD).preimage continuous_subtype_val
    using 1
  ext z
  exact ⟨fun ⟨x, hx⟩ => ⟨x.1, x.2, congrArg Subtype.val hx⟩,
    fun ⟨x, hx, hz⟩ => ⟨⟨x, hx⟩, Subtype.ext hz⟩⟩

/-- The filling off the disc and the boundary misses the boundary of the trace. -/
theorem inlMap_discComplement_notMem_boundary (hQ : IsTopologicalManifold 4 Q) (he : IsEmbedding e)
    (heb : range e = boundary 4 Q) (x : ↥(D ∪ boundary 4 Q)ᶜ) :
    inlMap (e ∘ T.circleTubeMap) handleTorus x.1 ∉
      boundary 4 (Glued (e ∘ T.circleTubeMap) handleTorus) := by
  have hj : IsEmbedding (e ∘ T.circleTubeMap) :=
    he.comp T.isOpenEmbedding_circleTubeMap.isEmbedding
  rw [boundary_glued hQ hj ((range_comp_subset_range _ _).trans heb.subset)
    isTopologicalManifold_handle isEmbedding_handleTorus range_handleTorus_subset]
  rintro (⟨x', hx', hl⟩ | ⟨q, -, hl⟩)
  · exact x.2 (Or.inr ((isClosedEmbedding_inlMap hQ hj isTopologicalManifold_handle
      isEmbedding_handleTorus).injective hl ▸ hx'.1))
  · obtain ⟨q', -, hq', -⟩ :=
      (inlMap_eq_inrMap_iff hj.injective isEmbedding_handleTorus.injective).1 hl.symm
    exact x.2 (Or.inr (hq' ▸ heb.subset (mem_range_self _)))

/-- **A loop of degree one off the disc and the boundary.**  A meridian of the knot, pushed into
the interior. -/
theorem exists_loop_discComplement (hQ : IsTopologicalManifold 4 Q) (he : IsEmbedding e)
    (heb : range e = boundary 4 Q) (hD : IsSliceDisc D (e '' L.carrier))
    (haS : aS ∈ singularCocyclesB ℤ ↥(traceSphere T e D)ᶜ ℤ 1) {u : ℤ} (hu : IsUnit u)
    (hturn : ∀ (d : ℤ) (p₀ : PuncturedHandle) {w : ↥(traceSphere T e D)ᶜ} (c : Path w w),
      (∀ s, (c s).1 = inrMap _ _ (handleTurn d (s, p₀)).1) → aS (ofPath c) = u * d) :
    ∃ (w : ↥(D ∪ boundary 4 Q)ᶜ) (γ : Path w w),
      aS (ofPath (γ.map (discComplementIncl (T := T) he heb hD).continuous)) = 1 := by
  have hj : IsEmbedding (e ∘ T.circleTubeMap) :=
    he.comp T.isOpenEmbedding_circleTubeMap.isEmbedding
  let p₀ : PuncturedHandle := ⟨⟨(1 / 2, 1), mem_closedBall_zero_iff.2 (by
    simp [Prod.norm_mk]; norm_num)⟩, by norm_num⟩
  let z : I → ℂ := fun s => (Circle.exp (2 * π * u * (s : ℝ)) : ℂ) * (1 / 2)
  have hz : ∀ s, ‖z s‖ = 1 / 2 := fun s => by
    simp only [z, norm_mul, Circle.norm_coe, one_mul]
    norm_num
  have hcD : ∀ s, e (T.circleTubeMap (1, z s)) ∈ Dᶜ := fun s h => by
    have h' := (circleTubeMap_mem_disc_iff he heb hD (1, z s)).1 h
    have h'' := hz s
    rw [show z s = 0 from h', norm_zero] at h''
    norm_num at h''
  let c : Path (⟨_, hcD 0⟩ : ↥Dᶜ) ⟨_, hcD 0⟩ :=
    { toFun := fun s => ⟨_, hcD s⟩
      continuous_toFun := (e.continuous.comp (T.circleTubeMap.continuous.comp
        (continuous_const.prodMk (by fun_prop)))).subtype_mk _
      source' := rfl
      target' := Subtype.ext (congrArg (fun w => e (T.circleTubeMap (1, w))) (by
        simp only [z, Set.Icc.coe_zero, Set.Icc.coe_one, mul_zero, mul_one]
        rw [mul_comm (2 * π) (u : ℝ), Circle.exp_int_mul_two_pi, Circle.exp_zero])) }
  let jQ : C(↥Dᶜ, ↥(traceSphere T e D)ᶜ) :=
    ⟨fun x => ⟨inlMap _ _ x.1, mt (inlMap_mem_traceSphere_iff he heb hD x.1).1 x.2⟩,
      ((inlMap _ _).continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hval : aS (ofPath (c.map jQ.continuous)) = 1 := by
    rw [hturn u p₀ _ fun s => ?_, Int.isUnit_mul_self hu]
    refine (inlMap_eq_inrMap_iff hj.injective isEmbedding_handleTorus.injective).2
      ⟨(1, z s), by rw [hz]; norm_num, rfl, Subtype.ext ?_⟩
    rw [handleTorus_of_norm_le (by rw [hz]; norm_num), coe_handleTurn]
    exact Prod.ext rfl Circle.coe_one
  obtain ⟨G, hG0, hG1, -⟩ := exists_push_interior_compl hQ he heb hD.isProperSubmanifold.2.1
  let K : C(I × I, ↥(traceSphere T e D)ᶜ) :=
    jQ.comp (G.comp ⟨fun q => (c q.2, q.1), by fun_prop⟩)
  let γ : Path (⟨(G (c 0, 1)).1, fun h => h.elim (G (c 0, 1)).2 (hG1 _)⟩ : ↥(D ∪ boundary 4 Q)ᶜ)
      ⟨(G (c 0, 1)).1, fun h => h.elim (G (c 0, 1)).2 (hG1 _)⟩ :=
    { toFun := fun s => ⟨(G (c s, 1)).1, fun h => h.elim (G (c s, 1)).2 (hG1 _)⟩
      continuous_toFun := (continuous_subtype_val.comp (G.continuous.comp
        (c.continuous.prodMk continuous_const))).subtype_mk _
      source' := rfl
      target' := Subtype.ext (congrArg (fun w => (G (w, 1)).1) (c.target.trans c.source.symm)) }
  refine ⟨_, γ, Eq.trans ?_ hval⟩
  refine (apply_ofPath_eq_of_freeHomotopy haS K (fun t => ?_) _ _ (fun s => ?_) fun s => ?_).symm
  · exact congrArg (fun w => jQ (G (w, t))) (c.source.trans c.target.symm)
  · exact congrArg jQ (hG0 (c s)).symm
  · rfl

omit [CompactSpace Q] in
/-- The cover is the complement of the branch set. -/
theorem exists_homeomorph_compl {X : Type} [TopologicalSpace X] {S : Set X}
    {a : singularCochain ↥Sᶜ ℤ 1} {n : ℕ} (C : DegreeCover a n) :
    ∃ h : C.E ≃ₜ ↥(Completion.proj (p := C.proj) ⁻¹' S)ᶜ,
      ∀ z, (h z : Completion C.proj) = Completion.ofCover z := by
  have hι := Completion.isOpenEmbedding_ofCover (p := ⇑C.proj) C.proj.continuous
  let g : C.E → ↥(Completion.proj (p := C.proj) ⁻¹' S)ᶜ := fun z =>
    ⟨Completion.ofCover z, (C.proj z).2⟩
  have hg : IsEmbedding g :=
    IsEmbedding.of_comp (hι.continuous.subtype_mk _) continuous_subtype_val hι.isEmbedding
  exact ⟨hg.toHomeomorphOfSurjective fun v => (Completion.exists_ofCover_of_proj_notMem v.2).imp
    fun z hz => Subtype.ext hz, fun z => rfl⟩

/-- A point of the handle over the centre of the core. -/
private def halfPoint : PuncturedHandle :=
  ⟨⟨(1 / 2, 0), mem_closedBall_zero_iff.2 (by simp [Prod.norm_mk]; norm_num)⟩, by norm_num⟩

/-- The branch set without a point is a plane. -/
theorem exists_branchSpherePlane (hQ : IsTopologicalManifold 4 Q) (he : IsEmbedding e)
    (hD : IsSliceDisc D (e '' L.carrier)) (C : DegreeCover aS n) :
    ∃ s₀ ∈ Completion.proj (p := C.proj) ⁻¹' traceSphere T e D,
      ∃ g : ℝ × ℝ → Completion C.proj, IsEmbedding g ∧
        range g = Completion.proj ⁻¹' traceSphere T e D \ {s₀} := by
  obtain ⟨x₀, hx₀, g₀, hg₀, hg₀r⟩ := exists_spherePlane (T := T) hQ he hD
  exact ⟨Completion.ofBranch ⟨x₀, hx₀⟩, hx₀, exists_branchPlane hx₀ hg₀ hg₀r⟩

/-- **The tower over the complement of the disc.** -/
theorem exists_discTower_trace [ConnectedSpace Q] (hQ : IsTopologicalManifold 4 Q)
    (he : IsEmbedding e) (heb : range e = boundary 4 Q) (hD : IsSliceDisc D (e '' L.carrier))
    (haS : aS ∈ singularCocyclesB ℤ ↥(traceSphere T e D)ᶜ ℤ 1)
    (hturn : ∀ (d : ℤ) (p₀ : PuncturedHandle) {w : ↥(traceSphere T e D)ᶜ} (c : Path w w),
      (∀ s, (c s).1 = inrMap _ _ (handleTurn d (s, p₀)).1) → aS (ofPath c) = d)
    {ε : ℤ} (hε : IsUnit ε) [NeZero n] (C : DegreeCover aS n) :
    ∃ (E : Type) (_ : TopologicalSpace E) (_ : AddAction ℤ E) (r : C(E, ↥(D ∪ boundary 4 Q)ᶜ))
      (q₀ : C(E, ↥(C.proj ⁻¹' range (discComplementIncl (T := T) he heb hD))))
      (π₁ : C(↥(C.proj ⁻¹' range (discComplementIncl (T := T) he heb hD)),
        ↥(D ∪ boundary 4 Q)ᶜ)) (bd : E → ℤ),
      IsAddQuotientCoveringMap r ℤ ∧ PathConnectedSpace E ∧ LocallyPathConnectedSpace E ∧
      LocallyPathConnectedSpace ↥(C.proj ⁻¹' range (discComplementIncl (T := T) he heb hD)) ∧
      T2Space ↥(C.proj ⁻¹' range (discComplementIncl (T := T) he heb hD)) ∧
      IsLocalHomeomorph q₀ ∧ Surjective q₀ ∧
      (∀ e e', q₀ e = q₀ e' ↔ ∃ k : ℤ, ((n : ℤ) * k) +ᵥ e = e') ∧
      IsCoveringMap π₁ ∧ IsClosedMap π₁ ∧ (∀ x, (π₁ ⁻¹' {x}).Finite) ∧
      (∀ τ, bd (toMap τ (stdSimplex.vertex 0)) + ε * C.degree (singularSimplexMap 1
        ((subsetInclusion (C.proj ⁻¹' range (discComplementIncl (T := T) he heb hD))).comp q₀) τ) =
        bd (toMap τ (stdSimplex.vertex 1))) ∧
      ∀ e, bd ((n : ℤ) +ᵥ e) = 1 + bd e := by
  have := hQ.t2Space
  have := pathConnectedSpace_discComplement hQ hD
  obtain ⟨w, γ, hγ⟩ := exists_loop_discComplement (aS := ε • aS) hQ he heb hD
    (Submodule.smul_mem _ ε haS) hε fun d p₀ _ c hc => congrArg (ε * ·) (hturn d p₀ c hc)
  exact exists_signedTower (convexModel_discComplement hQ hD)
    (isOpenEmbedding_discComplementIncl (T := T) hQ he heb hD) haS hε γ hγ C

/-- **The completion over the trace.**  It is a compact manifold with a flat branch set, and its
boundary lies over the boundary of the trace. -/
theorem completion_trace {k : Fin 1 × Circle → Sphere₃}
    (hQ : IsTopologicalManifold 4 Q) (he : IsEmbedding e) (heb : range e = boundary 4 Q)
    (hD : IsSliceDisc D (e '' range k)) (hk : ∀ i t, k (i, Circle.exp t) = L i t)
    [NeZero n] (C : DegreeCover aS n) (hC : IsTotallyBranched C.proj C.deck) {N : Type}
    [TopologicalSpace N] {iP : C(N, Completion C.proj)}
    (hiP : range iP = boundary 4 (Completion C.proj)) :
    IsTopologicalManifold 4 (Glued (e ∘ T.circleTubeMap) handleTorus) ∧
      IsClosed (traceSphere T e D) ∧
      Disjoint (traceSphere T e D) (boundary 4 (Glued (e ∘ T.circleTubeMap) handleTorus)) ∧
      IsTopologicalManifold 4 (Completion C.proj) ∧ CompactSpace (Completion C.proj) ∧
      (∀ v ∈ Completion.proj (p := C.proj) ⁻¹' traceSphere T e D,
        HasFlatChartAt 4 2 (Completion.proj (p := C.proj) ⁻¹' traceSphere T e D) v) ∧
      range iP = Completion.proj ⁻¹' boundary 4 (Glued (e ∘ T.circleTubeMap) handleTorus) := by
  have := hQ.t2Space
  have hX := isTopologicalManifold_glued hQ (he.comp T.isOpenEmbedding_circleTubeMap.isEmbedding)
    ((range_comp_subset_range _ _).trans heb.subset) isTopologicalManifold_handle
    isEmbedding_handleTorus range_handleTorus_subset
  have := hX.t2Space
  obtain ⟨hSc, hSflat, hSb⟩ := hasFlatChartAt_traceSphere (T := T) hQ he heb hD hk
  have hP := hC.isTopologicalManifold C.isCoveringMap (NeZero.pos n) C.card_fiber hX
    ⟨by norm_num, hSc, fun x hx => Or.inl (hSflat x hx)⟩
  have := hP.t2Space
  refine ⟨hX, hSc, hSb, hP, compactSpace_completion hSc C.isCoveringMap fun y =>
    (Nat.card_pos_iff.1 (by rw [C.card_fiber y]; exact NeZero.pos n)).2, fun v hv => ?_,
    hiP.trans (Set.ext (C.mem_boundary_trace_iff hQ he heb hD hk hC).2)⟩
  rw [Completion.eq_ofBranch_of_proj_mem hv]
  exact hC.hasFlatChartAt C.isCoveringMap (NeZero.pos n) C.card_fiber _ (hSflat _ hv)

/-- **The side of a disc and a solution is silent.**  Let the degree `aS` read the phase on the
boundary of the trace and `aSn` be a unit times the degree upstairs. -/
theorem exists_isSilentPiece_trace [ConnectedSpace Q] {k : Fin 1 × Circle → Sphere₃}
    (hQ : IsTopologicalManifold 4 Q) (he : IsEmbedding e) (heb : range e = boundary 4 Q)
    (hD : IsSliceDisc D (e '' range k)) (hk : ∀ i t, k (i, Circle.exp t) = L i t)
    (h1 : Subsingleton (integralH1 Q)) {m : ℕ} (hm : 3 ≤ m) {M Z : Type} [TopologicalSpace M]
    [ConnectedSpace M] [CompactSpace M] [TopologicalSpace Z] {i : C(M, Z)}
    (hsol : IsSolution m i) (ι : C(Z, Q))
    (hι : IsOpenEmbedding fun x : ↥(boundary 4 Z)ᶜ => ι x) (hdisj : Disjoint (range ι) D)
    (hH : Bijective (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom ι)))
    {eP : C(T.ZeroSurgerySpace, Glued (e ∘ T.circleTubeMap) handleTorus)}
    (hext : ∀ x : T.exterior, eP (T.toSurgery x) = inlMap _ _ (e x))
    (hnew : ∀ q, eP (T.newTorus q) = inrMap _ _ (newTorusPoint q))
    {U : C(T.ZeroSurgerySpace, Circle)} (hU : ∀ q, U (T.newTorus q) = q.2)
    (haS : aS ∈ singularCocyclesB ℤ ↥(traceSphere T e D)ᶜ ℤ 1)
    (hphase : ∀ iS : C(T.ZeroSurgerySpace, ↥(traceSphere T e D)ᶜ), (∀ x, (iS x).1 = eP x) →
      ∀ {x : T.ZeroSurgerySpace} (γ : Path x x),
        aS (ofPath (γ.map iS.continuous)) = phaseCochain U (ofPath γ))
    [NeZero n] (C : DegreeCover aS n) (hC : IsTotallyBranched C.proj C.deck)
    {N : Type} [TopologicalSpace N] {iP : C(N, Completion C.proj)}
    (hiP : range iP = boundary 4 (Completion C.proj)) {ε : ℤ} (hε : IsUnit ε)
    {aSn : singularCochain ↥(Completion.proj (p := C.proj) ⁻¹' traceSphere T e D)ᶜ ℤ 1}
    (haSn : ∀ g : C(C.E, ↥(Completion.proj (p := C.proj) ⁻¹' traceSphere T e D)ᶜ),
      (∀ z, (g z : Completion C.proj) = Completion.ofCover z) →
        ∀ τ, aSn (singularSimplexMap 1 g τ) = ε * C.degree τ)
    {B : ℕ} [NeZero B] (hB : IsPrimePow B) {aA : singularCochain (Completion C.proj) (ZMod B) 1}
    (haA : aA ∈ singularCocyclesB ℤ (Completion C.proj) (ZMod B) 1)
    (OP : singularChain
        ↥(range iP ∪ Completion.proj (p := C.proj) ⁻¹' traceSphere T e D)ᶜ 4 →
      ↥(range iP ∪ Completion.proj (p := C.proj) ⁻¹' traceSphere T e D)ᶜ → Prop) :
    ∃ F : ℂ[X], F ≠ 0 ∧ ∀ (N₀ : ℕ) [NeZero N₀]
      (χc : Multiplicative (ZMod B × ZMod N₀) →* Circle),
      F.eval (χc (Multiplicative.ofAdd (0, 1)) : ℂ) ≠ 0 →
        IsSilentPiece iP (Completion.proj (p := C.proj) ⁻¹' traceSphere T e D) aA
          (fun τ => (aSn τ : ZMod N₀)) OP χc := by
  obtain ⟨p, l, hp, -, rfl⟩ := (isPrimePow_nat_iff B).1 hB
  have : Fact p.Prime := ⟨hp⟩
  have := hQ.t2Space
  have hrange : range k = L.carrier := range_eq_carrier_of_exp hk
  have hDc : IsSliceDisc D (e '' L.carrier) := hrange ▸ hD
  obtain ⟨hX, hSc, hSb, hP, _, hflat, hiP'⟩ := completion_trace hQ he heb hD hk C hC hiP
  have := hX.t2Space
  have := hP.t2Space
  obtain ⟨h, hh⟩ : ∃ h : C.E ≃ₜ ↥(Completion.proj (p := C.proj) ⁻¹' traceSphere T e D)ᶜ,
      ∀ z, (h z : Completion C.proj) = Completion.ofCover z :=
    exists_homeomorph_compl C
  have hturn : ∀ (d : ℤ) (p₀ : PuncturedHandle) {w : ↥(traceSphere T e D)ᶜ} (c : Path w w),
      (∀ s, (c s).1 = inrMap _ _ (handleTurn d (s, p₀)).1) → aS (ofPath c) = d :=
    fun d p₀ _ c hc => apply_ofPath_eq_of_handleTurn hQ he heb hDc hext hnew hU haS hphase d p₀ c hc
  -- the filling off the disc and the boundary
  obtain ⟨E, _, _, r, q₀, π₁, bd, hr, _, _, _, _, hq₀, hq₀s, hq₀f, hπ₁, hπ₁c, hπ₁f, hbd,
    hbdv⟩ := exists_discTower_trace hQ he heb hDc haS hturn hε C
  have := pathConnectedSpace_discComplement hQ hDc
  obtain ⟨hH₁, f, hf, -, d₂, g, hg, hd₂⟩ :=
    exists_discComplement_generators hQ hDc h1 hsol ι hι hdisj hH
  obtain ⟨O₁, hO₁⟩ := exists_isOrientation_discComplement hQ hDc h1
  have hjo := isOpenEmbedding_discComplementIncl (T := T) hQ he heb hDc
  -- the part of the completion off the boundary and the surface
  obtain ⟨-, θ, -, hθv, hθ, hθc, hθf⟩ := C.exists_completionPart hiP'
    (j := ⟨fun w => ⟨w.1, fun h => w.2 (Or.inr h)⟩, continuous_subtype_val.subtype_mk _⟩)
    fun _ => rfl
  have hbX : IsClosed (boundary 4 (Glued (e ∘ T.circleTubeMap) handleTorus)) :=
    isClosed_boundary_of_forall_exists_chart hX.exists_halfSpace_chart
  obtain ⟨e₀, he₀, hiPc, hSnc, he₀r, heq⟩ := exists_pieceEmbedding hSc hbX C.proj.continuous hjo
    (inlMap_discComplement_notMem_boundary (T := T) hQ he heb) hiP'
  -- the plane in the branch set
  obtain ⟨s₀, hs₀, g₁, hg₁, hg₁r⟩ := exists_branchSpherePlane (T := T) hQ he hDc C
  -- the lifted turns
  have hloc := exists_primitive_near (convexModel_topologicalManifold hP) haA
  refine exists_isSilentPiece hr p hH₁ g hg (isShiftFG_discComplement hQ hDc) hO₁ hm hsol f hf
    hd₂
    (NeZero.ne n) hq₀ hq₀s hq₀f hπ₁ hπ₁c hπ₁f e₀ he₀ l haA hloc aSn bd (fun τ => ?_) hbdv hiPc
    hSnc ?_ hflat (s₀ := s₀) hs₀ hg₁ hg₁r hQ he heb hD hk (θ := θ) hθ hθc hθf
    ?_ (n * ε) halfPoint (fun x y γ hγ => ?_) OP
  · have hc := heq (h : C(C.E, ↥(Completion.proj (p := C.proj) ⁻¹' traceSphere T e D)ᶜ)) hh
    have hb := apply_singularSimplexMap_comp hc q₀ (φ := aSn) (ψ := fun σ' => ε * C.degree σ')
      (haSn (h : C(C.E, ↥(Completion.proj (p := C.proj) ⁻¹' traceSphere T e D)ᶜ)) hh) τ
    rw [hb]
    exact hbd τ
  · exact Disjoint.mono_right hiP'.le (hSb.preimage _)
  · rintro v ⟨x, hx, hxv⟩
    refine he₀r v ⟨⟨x, fun h' => hx h'.symm⟩, ?_⟩
    exact hxv.trans (hθv v)
  · have ht := C.apply_of_turns_compl hQ he heb hDc hSc (n * ε) ε halfPoint
      (fun w c hc => hturn _ halfPoint c hc) haA iP h hh
      (haSn (h : C(C.E, ↥(Completion.proj (p := C.proj) ⁻¹' traceSphere T e D)ᶜ)) hh) γ
      fun s => (hθv (γ s)).symm.trans (hγ s)
    exact ⟨ht.1, ht.2.1, ht.2.2.trans (Int.isUnit_mul_self hε)⟩

end FarTopology.CG
