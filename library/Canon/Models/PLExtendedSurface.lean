/-
Piecewise linear extended surfaces: disc, annulus, pair of pants, pants with a disc, torus.
-/
import Canon.Topology.PiecewiseLinear.ExtendedSurface
import Canon.Models.PLTorus.Final
import Canon.Models.PLTorus.LawAgreement
import Canon.Models.Given_8f384dc2

/-!
# Models of piecewise linear extended surfaces

The planar surfaces of `Given_8f384dc2.Cap` have crossing number zero on all pairs of cycles: the
crossing sign of an edge and a dual edge is a coboundary in the edge plus one in the dual edge,
and the integral tables of `Given_8f384dc2.Cap` exhibit this. So their whole first homology is the Lagrangian
subspace. The torus carries the meridian line.

## Main results

* `PLExtendedSurfaceModel.disc`, `annulus`, `pants`, `pantsDisc`: the planar extended surfaces.
-/

open Geometry Geometry.SimplicialComplex PLIntersection Given_8f384dc2

noncomputable section

namespace PLExtendedSurfaceModel

open scoped Classical in
/-- An oriented surface with parameterised boundary and vanishing crossing numbers of cycles,
with its whole first homology as Lagrangian subspace. -/
@[reducible] def ofPlanar (Y : ExtendedSurface)
    (h : ∀ (c : Edge Y.pl →₀ ℝ) (_ : edgeSing Y.pl c ∈ Zc ℝ Y.carrier)
      (d : DualEdge Y.pl →₀ ℝ) (_ : dualSing Y.pl d ∈ Zc ℝ Y.carrier),
      crossing Y.pl Y.orientation c d = 0) : PLExtendedSurface where
  carrier := Y.carrier
  pl := Y.pl
  orientation := Y.orientation
  boundaryIndex := Y.boundaryIndex
  param i := ⟨Y.param i, Y.param_injective i⟩
  param_isPLMap := Y.param_isPLMap
  param_disjoint := Y.param_disjoint
  iUnion_range_param := Y.iUnion_range_param
  param_orientation := Y.param_orientation
  lagrangian := ⊤
  isLagrangian := ⟨fun c hc d hd _ _ => h c hc d hd, fun _ _ _ => le_top⟩

open scoped Classical in
/-- The disc `(D², 0)`: one triangle, one parameterised circle. -/
abbrev disc : PLExtendedSurface := ofPlanar Cap.SD fun c hc d hd =>
  Cap.crossing_eq_zero_of_cert Cap.TD Cap.posD Cap.manD Cap.sgnD Cap.isCertD c hc d hd

open scoped Classical in
/-- The pair of pants, with its whole first homology. -/
abbrev pants : PLExtendedSurface := ofPlanar Cap.SP fun c hc d hd =>
  Cap.crossing_eq_zero_of_cert Cap.TP Cap.posP Cap.manP Cap.sgnP Cap.isCertP c hc d hd

open scoped Classical in
/-- The annulus, with its whole first homology. -/
abbrev annulus : PLExtendedSurface := ofPlanar Cap.SA fun c hc d hd =>
  Cap.crossing_eq_zero_of_cert Cap.TA Cap.posP Cap.manA Cap.sgnA Cap.isCertA c hc d hd

open scoped Classical in
/-- The pair of pants next to a disc. -/
abbrev pantsDisc : PLExtendedSurface := ofPlanar Cap.SW fun c hc d hd =>
  Cap.crossing_eq_zero_of_cert Cap.TW Cap.posW Cap.manW Cap.sgnW Cap.isCertW c hc d hd

section Simplicial

open Set

variable {M N : ℕ} {ι₁ ι₂ : Type} {TL₁ : List (Fin M × Fin M × Fin M)} {pz₁ : Fin M → ℤ × ℤ}
  {circ₁ : ι₁ → Fin 3 → Fin M} {inn₁ : ι₁ → Fin 3 → Fin M}
  {s₁ : Cap.SurfOK TL₁ pz₁ circ₁ inn₁}
  {hM₁ : (Cap.canon (TL₁.map Cap.tri)).IsCombinatorialManifoldWithBoundary 2}
  {hok₁ : Cap.SgnOK (TL₁.map Cap.tri) pz₁}
  {TL₂ : List (Fin N × Fin N × Fin N)} {pz₂ : Fin N → ℤ × ℤ}
  {circ₂ : ι₂ → Fin 3 → Fin N} {inn₂ : ι₂ → Fin 3 → Fin N}
  {s₂ : Cap.SurfOK TL₂ pz₂ circ₂ inn₂}
  {hM₂ : (Cap.canon (TL₂.map Cap.tri)).IsCombinatorialManifoldWithBoundary 2}
  {hok₂ : Cap.SgnOK (TL₂.map Cap.tri) pz₂}
  {hc₁ : ∃ U V, Cap.IsCert TL₁ pz₁ U V} {hc₂ : ∃ U V, Cap.IsCert TL₂ pz₂ U V}

open scoped Classical in
/-- A simplicial map between list surfaces is piecewise linear. -/
theorem isPL_push (h₁ h₂) (f : Fin M → Fin N)
    (hmem : ∀ t ∈ TL₁, (f t.1, f t.2.1, f t.2.2) ∈ TL₂) :
    PLExtendedSurface.IsPL (ofPlanar (Cap.mkSurf TL₁ pz₁ circ₁ inn₁ s₁ hM₁ hok₁ hc₁) h₁)
      (ofPlanar (Cap.mkSurf TL₂ pz₂ circ₂ inn₂ s₂ hM₂ hok₂ hc₂) h₂) (Cap.pushC f TL₁ TL₂ hmem) :=
  ⟨Cap.canon_faces_finite _, Cap.canon (TL₁.map Cap.tri), Cap.canon_faces_finite _, rfl,
    fun _ _ => ⟨(Cap.pushL f).toAffineMap, fun _ _ => rfl⟩⟩

open scoped Classical in
/-- An orientation preserving simplicial map preserves orientation. -/
theorem isOrientationPreserving_push (h₁ h₂) (f : Fin M → Fin N)
    (hmem : ∀ t ∈ TL₁, (f t.1, f t.2.1, f t.2.2) ∈ TL₂)
    (hsg : ∀ i j k, Cap.sgnB TL₁ pz₁ i j k = 1 → Cap.sgnB TL₂ pz₂ (f i) (f j) (f k) = 1) :
    PLExtendedSurface.IsOrientationPreserving
      (ofPlanar (Cap.mkSurf TL₁ pz₁ circ₁ inn₁ s₁ hM₁ hok₁ hc₁) h₁)
      (ofPlanar (Cap.mkSurf TL₂ pz₂ circ₂ inn₂ s₂ hM₂ hok₂ hc₂) h₂) (Cap.pushC f TL₁ TL₂ hmem) :=
  fun c hc => ⟨_, Cap.posChart_push (h₁ := s₁) (hok₁ := hok₁) (h₂ := s₂) (hM₂ := hM₂) (hok₂ := hok₂) (hc₁ := hc₁)
    (hc₂ := hc₂)
    f hmem hsg c hc, .refl⟩

open scoped Classical in
/-- The simplicial homeomorphism of a relabelling of the vertices. -/
def pushHomeo (f : Fin M ≃ Fin N) (hmem : ∀ t ∈ TL₁, (f t.1, f t.2.1, f t.2.2) ∈ TL₂)
    (hmem' : ∀ t ∈ TL₂, (f.symm t.1, f.symm t.2.1, f.symm t.2.2) ∈ TL₁) :
    (Cap.canon (TL₁.map Cap.tri)).space ≃ₜ (Cap.canon (TL₂.map Cap.tri)).space where
  toFun := Cap.pushC f TL₁ TL₂ hmem
  invFun := Cap.pushC f.symm TL₂ TL₁ hmem'
  left_inv x := Subtype.ext (by
    show Cap.pushL f.symm (Cap.pushL f x.1) = x.1
    rw [Cap.pushL_comp, f.symm_comp_self, Cap.pushL_id])
  right_inv x := Subtype.ext (by
    show Cap.pushL f (Cap.pushL f.symm x.1) = x.1
    rw [Cap.pushL_comp, f.self_comp_symm, Cap.pushL_id])
  continuous_toFun := (Cap.pushC f TL₁ TL₂ hmem).continuous
  continuous_invFun := (Cap.pushC f.symm TL₂ TL₁ hmem').continuous

end Simplicial

/-- The rotation of the triangle. -/
def rotPerm : Equiv.Perm (Fin 3) := finRotate 3

/-- The reflection of the triangle that fixes the vertex `0`. -/
def flipPerm : Equiv.Perm (Fin 3) := Equiv.swap 1 2

/-- Two triangles. -/
def TTwo : List (Fin 6 × Fin 6 × Fin 6) := [(0, 1, 2), (3, 4, 5)]

/-- Their positions, one copy of the model triangle twice. -/
def posTwo : Fin 6 → ℤ × ℤ :=
  ![(12, 0), (0, 12), (-12, -12), (12, 0), (0, 12), (-12, -12)]

/-- Their two boundary circles. -/
def circTwo : Fin 2 → Fin 3 → Fin 6 := ![![0, 1, 2], ![3, 4, 5]]

/-- The third vertices of the triangles on the boundary edges. -/
def innTwo : Fin 2 → Fin 3 → Fin 6 := ![![2, 0, 1], ![5, 3, 4]]

set_option maxRecDepth 8000 in
theorem manTwo : (Cap.canon (TTwo.map Cap.tri)).IsCombinatorialManifoldWithBoundary 2 :=
  Cap.canon_isManifold _ 0 ![(false, [1, 2]), (false, [0, 2]), (false, [0, 1]), (false, [4, 5]),
    (false, [3, 5]), (false, [3, 4])] (by decide)

theorem sgnTwo : Cap.SgnOK (TTwo.map Cap.tri) posTwo := Cap.sgnOK_of_bool _ _ (by decide)

set_option maxRecDepth 8000 in
theorem surfTwo : Cap.SurfOK TTwo posTwo circTwo innTwo :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩

set_option maxRecDepth 8000 in
theorem isCertTwo : Cap.IsCert TTwo posTwo [] [] := by decide +kernel

open scoped Classical in
/-- Two discs. -/
abbrev twoDiscs : PLExtendedSurface :=
  ofPlanar (Cap.mkSurf TTwo posTwo circTwo innTwo surfTwo manTwo sgnTwo ⟨_, _, isCertTwo⟩) fun c hc d hd =>
    Cap.crossing_eq_zero_of_cert TTwo posTwo manTwo sgnTwo isCertTwo c hc d hd

/-- The exchange of the two triangles. -/
def exchangePerm : Equiv.Perm (Fin 6) :=
  Equiv.swap 0 3 * Equiv.swap 1 4 * Equiv.swap 2 5

theorem exchange_mem :
    (∀ t ∈ TTwo, (exchangePerm t.1, exchangePerm t.2.1, exchangePerm t.2.2) ∈ TTwo) ∧
      ∀ t ∈ TTwo, (exchangePerm.symm t.1, exchangePerm.symm t.2.1, exchangePerm.symm t.2.2) ∈ TTwo :=
  ⟨by unfold TTwo; decide +kernel, by unfold TTwo; decide +kernel⟩

theorem exchange_sgn : ∀ i j k, Cap.sgnB TTwo posTwo i j k = 1 →
    Cap.sgnB TTwo posTwo (exchangePerm i) (exchangePerm j) (exchangePerm k) = 1 := by
  decide +kernel

theorem exchange_sgn' : ∀ i j k, Cap.sgnB TTwo posTwo i j k = 1 →
    Cap.sgnB TTwo posTwo (exchangePerm.symm i) (exchangePerm.symm j) (exchangePerm.symm k) = 1 := by
  decide +kernel

theorem exchange_circ : ∀ i, exchangePerm ∘ circTwo i = circTwo (Equiv.swap 0 1 i) := by decide

open scoped Classical in
/-- The exchange of the two discs, a homeomorphism of extended surfaces. -/
def exchange : PLExtendedSurface.Homeo twoDiscs twoDiscs :=
  ⟨pushHomeo exchangePerm exchange_mem.1 exchange_mem.2,
    isPL_push _ _ exchangePerm exchange_mem.1,
    isPL_push _ _ exchangePerm.symm exchange_mem.2,
    fun i => ⟨Equiv.swap 0 1 i, fun s => Subtype.ext (by
      show Cap.pushL exchangePerm (Cap.Pm (circTwo i) s.1) = Cap.Pm _ s.1
      rw [Cap.pushL_Pm, exchange_circ])⟩,
    isOrientationPreserving_push _ _ exchangePerm exchange_mem.1 exchange_sgn⟩

section Torus

open LagrangianTorusModel PLTorusModel

open scoped Classical in
/-- A staircase triangulation of the torus with the data that make it an oriented surface whose
intersection form is the standard one. -/
structure TorusData where
  /-- The complex. -/
  K : SimplicialComplex ℝ E9
  manifold : K.IsCombinatorialManifold 2
  /-- The marginal coordinates. -/
  coords : K.space ≃ₜ Circ × Circ
  /-- The angle. -/
  angle : Circ ≃ₜ T
  /-- The orientation. -/
  orientation : K.Orientation 2
  faces : K.faces = staircaseFaces
  boundary : (K.boundary 2).faces = ∅
  positive : IsStaircaseOrientation orientation
  law : PLIntersection.IsPLIntersectionForm (plTorus K manifold coords angle) orientation torusH1Form

open scoped Classical in
theorem nonempty_torusData : Nonempty TorusData := by
  obtain ⟨K, hF⟩ := staircaseComplexGoal
  obtain ⟨hK, hB⟩ := manifoldArm polygonSphereGoal_six K hF
  obtain ⟨h, hh⟩ := staircaseHomeoGoal K hF
  obtain ⟨θ, hθ⟩ := circleGoal
  obtain ⟨o, ho⟩ := staircaseOrientationGoal K hF
  exact ⟨⟨K, hK, h, θ, o, hF, hB, ho, (isPLIntersectionForm_iff _ _ _).2
    (lawArm edgeCycleGoal dualCycleGoal triangleVanishGoal vertexVanishGoal windingGoal tableGoal
      K hF hK h hh θ hθ o ho)⟩⟩

/-- A choice of such data; the examples use only its recorded properties. -/
def torusData : TorusData := Classical.choice nonempty_torusData

section Cycles

variable {X : Type} [TopologicalSpace X] (P : PLManifold 2 X)

/-- Three edges head to tail form a cycle. -/
theorem edgeBdry_triangle (e₀ e₁ e₂ : PLTorusModel.Edge P) (h₀ : e₀.1.2 = e₁.1.1)
    (h₁ : e₁.1.2 = e₂.1.1) (h₂ : e₂.1.2 = e₀.1.1) :
    edgeBdry P (Finsupp.single e₀ 1 + Finsupp.single e₁ 1 + Finsupp.single e₂ 1) = 0 := by
  unfold PLTorusModel.edgeBdry
  repeat rw [Finsupp.sum_add_index' (fun _ => by simp)
    (fun _ r s => by simp only [Finsupp.single_add]; abel)]
  repeat rw [Finsupp.sum_single_index (by simp)]
  rw [h₀, h₁, h₂]
  abel

/-- Six dual edges head to tail form a cycle. -/
theorem dualBdry_hexagon (f₀ f₁ f₂ f₃ f₄ f₅ : PLTorusModel.DualEdge P) (h₀ : f₀.1.2 = f₁.1.1)
    (h₁ : f₁.1.2 = f₂.1.1) (h₂ : f₂.1.2 = f₃.1.1) (h₃ : f₃.1.2 = f₄.1.1) (h₄ : f₄.1.2 = f₅.1.1)
    (h₅ : f₅.1.2 = f₀.1.1) :
    dualBdry P (Finsupp.single f₀ 1 + Finsupp.single f₁ 1 + Finsupp.single f₂ 1 +
      Finsupp.single f₃ 1 + Finsupp.single f₄ 1 + Finsupp.single f₅ 1) = 0 := by
  unfold PLTorusModel.dualBdry
  repeat rw [Finsupp.sum_add_index' (fun _ => by simp)
    (fun _ r s => by simp only [Finsupp.single_add]; abel)]
  repeat rw [Finsupp.sum_single_index (by simp)]
  rw [h₀, h₁, h₂, h₃, h₄, h₅]
  abel

variable (o : P.complex.Orientation 2)

/-- The crossing number is bilinear. -/
theorem crossing_three_six (e₀ e₁ e₂ : PLTorusModel.Edge P)
    (f₀ f₁ f₂ f₃ f₄ f₅ : PLTorusModel.DualEdge P) :
    PLTorusModel.crossing P o
      (Finsupp.single e₀ 1 + Finsupp.single e₁ 1 + Finsupp.single e₂ 1)
      (Finsupp.single f₀ 1 + Finsupp.single f₁ 1 + Finsupp.single f₂ 1 +
        Finsupp.single f₃ 1 + Finsupp.single f₄ 1 + Finsupp.single f₅ 1) =
      ([e₀, e₁, e₂].map fun e =>
        ([f₀, f₁, f₂, f₃, f₄, f₅].map fun f => PLTorusModel.crossSign P o e f).sum).sum := by
  unfold PLTorusModel.crossing
  repeat rw [Finsupp.sum_add_index' (fun _ => by simp)
    (fun _ r s => by simp only [add_mul, Finsupp.sum_add])]
  repeat rw [Finsupp.sum_single_index (by simp)]
  repeat rw [Finsupp.sum_add_index' (fun _ => by simp) (fun _ t t' => by ring)]
  repeat rw [Finsupp.sum_single_index (by simp)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, one_mul, add_zero]
  ring

end Cycles

open scoped Classical in
/-- On the staircase torus a horizontal cycle of edges crosses a vertical dual cycle once. -/
theorem exists_crossing_ne_zero (K : SimplicialComplex ℝ E9) (hF : K.faces = staircaseFaces)
    (hK : K.IsCombinatorialManifold 2) (h : K.space ≃ₜ Circ × Circ) (θ : Circ ≃ₜ T)
    (o : K.Orientation 2) (ho : IsStaircaseOrientation o) :
    ∃ (c : PLTorusModel.Edge (plTorus K hK h θ) →₀ ℝ)
      (d : PLTorusModel.DualEdge (plTorus K hK h θ) →₀ ℝ),
      PLTorusModel.edgeSing (plTorus K hK h θ) c ∈ FirstHomology.Zc ℝ torus2 ∧
      PLTorusModel.dualSing (plTorus K hK h θ) d ∈ FirstHomology.Zc ℝ torus2 ∧
      PLTorusModel.crossing (plTorus K hK h θ) o c d ≠ 0 := by
  have htab := tableGoal K hF
  have he : ∀ i : Fin 3, ({((i, 0) : Vtx), (i + 1, 0)} : Finset Vtx) ∈ edges ∧
      ((i, 0) : Vtx) ≠ (i + 1, 0) := by decide
  let e : Fin 3 → PLTorusModel.Edge (plTorus K hK h θ) := fun i =>
    ⟨(PLTorusModel.vtx (i, 0), PLTorusModel.vtx (i + 1, 0)),
      (htab.1 _ _).2 ⟨_, _, (he i).1, (he i).2, rfl, rfl⟩⟩
  have hcol : ∀ j : Fin 3, lowTri (0, j) ∈ triangles ∧ upTri (0, j) ∈ triangles ∧
      (lowTri (0, j) ∩ upTri (0, j)).card = 2 ∧ (upTri (0, j) ∩ lowTri (0, j + 1)).card = 2 := by
    decide
  let a : Fin 3 → PLTorusModel.DualEdge (plTorus K hK h θ) := fun j =>
    ⟨((lowTri (0, j)).image PLTorusModel.vtx, (upTri (0, j)).image PLTorusModel.vtx),
      (htab.2 _ _).2 ⟨_, (hcol j).1, _, (hcol j).2.1, (hcol j).2.2.1, rfl, rfl⟩⟩
  let b : Fin 3 → PLTorusModel.DualEdge (plTorus K hK h θ) := fun j =>
    ⟨((upTri (0, j)).image PLTorusModel.vtx, (lowTri (0, j + 1)).image PLTorusModel.vtx),
      (htab.2 _ _).2 ⟨_, (hcol j).2.1, _, (hcol (j + 1)).1, (hcol j).2.2.2, rfl, rfl⟩⟩
  let c : PLTorusModel.Edge (plTorus K hK h θ) →₀ ℝ :=
    Finsupp.single (e 0) 1 + Finsupp.single (e 1) 1 + Finsupp.single (e 2) 1
  let d : PLTorusModel.DualEdge (plTorus K hK h θ) →₀ ℝ :=
    Finsupp.single (a 0) 1 + Finsupp.single (b 0) 1 + Finsupp.single (a 1) 1 +
      Finsupp.single (b 1) 1 + Finsupp.single (a 2) 1 + Finsupp.single (b 2) 1
  refine ⟨c, d, (edgeCycleGoal _ _).2 (edgeBdry_triangle _ _ _ _ rfl rfl rfl),
    (dualCycleGoal _ _).2 (dualBdry_hexagon _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl), ?_⟩
  · have hone : ∀ (i : Fin 3) (f : PLTorusModel.DualEdge (plTorus K hK h θ)) (u u' : Finset Vtx),
        f.1.1 = u.image PLTorusModel.vtx → f.1.2 = u'.image PLTorusModel.vtx →
        u ∩ u' ≠ {(i, 0), (i + 1, 0)} → PLTorusModel.crossSign (plTorus K hK h θ) o (e i) f = 0 := by
      intro i f u u' h1 h2 hne
      refine if_neg fun hh => hne ?_
      have hh' : f.1.1 ∩ f.1.2 =
          ({((i, 0) : Vtx), (i + 1, 0)} : Finset Vtx).image PLTorusModel.vtx := by
        rw [Finset.image_insert, Finset.image_singleton]; exact hh
      rw [h1, h2] at hh'
      exact Finset.image_injective PLTorusModel.vtx_injective
        ((Finset.image_inter _ _ PLTorusModel.vtx_injective).trans hh')
    have z1 : ∀ i j : Fin 3, lowTri (0, j) ∩ upTri (0, j) ≠ {(i, 0), (i + 1, 0)} := by decide
    have z2 : ∀ i j : Fin 3, ¬(i = 0 ∧ j = 2) →
        upTri (0, j) ∩ lowTri (0, j + 1) ≠ {(i, 0), (i + 1, 0)} := by decide
    have za : ∀ i j, PLTorusModel.crossSign (plTorus K hK h θ) o (e i) (a j) = 0 :=
      fun i j => hone i _ _ _ rfl rfl (z1 i j)
    have zb : ∀ i j, ¬(i = 0 ∧ j = 2) →
        PLTorusModel.crossSign (plTorus K hK h θ) o (e i) (b j) = 0 :=
      fun i j hij => hone i _ _ _ rfl rfl (z2 i j hij)
    have hpos : PLTorusModel.crossSign (plTorus K hK h θ) o (e 0) (b 2) = 1 := by
      have hi : upTri ((0 : Fin 3), (2 : Fin 3)) ∩ lowTri (0, 2 + 1) = {(0, 0), (0 + 1, 0)} := by
        decide
      have hd : lowTri ((0 : Fin 3), (2 : Fin 3) + 1) \ {(0, 0), (0 + 1, 0)} = {(1, 1)} := by decide
      have hmem : (b 2).1.1 ∩ (b 2).1.2 = {(e 0).1.1, (e 0).1.2} := by
        show (upTri (0, 2)).image PLTorusModel.vtx ∩ (lowTri (0, 2 + 1)).image PLTorusModel.vtx = _
        refine (Finset.image_inter _ _ PLTorusModel.vtx_injective).symm.trans ?_
        rw [hi, Finset.image_insert, Finset.image_singleton]
        rfl
      refine (if_pos hmem).trans ?_
      show (∑ x ∈ (lowTri (0, 2 + 1)).image PLTorusModel.vtx \
        {PLTorusModel.vtx (0, 0), PLTorusModel.vtx (0 + 1, 0)},
          (o.toFun ![PLTorusModel.vtx (0, 0), PLTorusModel.vtx (0 + 1, 0), x] : ℝ)) = 1
      rw [show ({PLTorusModel.vtx (0, 0), PLTorusModel.vtx (0 + 1, 0)} : Finset E9) =
          ({((0, 0) : Vtx), (0 + 1, 0)} : Finset Vtx).image PLTorusModel.vtx by
            rw [Finset.image_insert, Finset.image_singleton],
        ← Finset.image_sdiff _ _ PLTorusModel.vtx_injective, hd, Finset.image_singleton,
        Finset.sum_singleton]
      exact_mod_cast (ho (0, 0)).1
    refine fun h0 => one_ne_zero (α := ℝ) (Eq.trans ?_
      ((crossing_three_six (plTorus K hK h θ) o (e 0) (e 1) (e 2) (a 0) (b 0) (a 1) (b 1) (a 2)
        (b 2)).symm.trans h0))
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, za,
      zb 0 0 (by decide), zb 0 1 (by decide), zb 1 0 (by decide), zb 1 1 (by decide),
      zb 1 2 (by decide), zb 2 0 (by decide), zb 2 1 (by decide), zb 2 2 (by decide), hpos]
    norm_num

open scoped Classical in
/-- The torus, with no boundary circle and the meridian line. -/
def torus : PLExtendedSurface where
  carrier := torus2
  pl := plTorus torusData.K torusData.manifold torusData.coords torusData.angle
  orientation := torusData.orientation
  boundaryIndex := Empty
  param i := i.elim
  param_isPLMap i := i.elim
  param_disjoint i := i.elim
  iUnion_range_param := by
    rw [Set.iUnion_of_empty]
    refine (Set.image_eq_empty.2 (Set.eq_empty_iff_forall_notMem.2 fun x hx => ?_)).symm
    obtain ⟨s, hs, -⟩ := Geometry.SimplicialComplex.mem_space_iff.1 hx
    exact Set.notMem_empty s (torusData.boundary ▸ hs)
  param_orientation i := i.elim
  lagrangian := meridianLine
  isLagrangian := by
    refine ⟨fun c hc d hd hcm hdm => ?_, fun V hV hle => ?_⟩
    · rw [← torusData.law c hc d hd]
      obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 hcm
      obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.1 hdm
      rw [← hr, ← hs]
      simp only [map_smul, LinearMap.smul_apply, torusH1Form_isAlt meridian, smul_zero]
    · by_contra hne
      have hlt : meridianLine < V := lt_of_le_of_ne hle fun h => hne h.symm.le
      have : FiniteDimensional ℝ (realH1 torus2) :=
        Module.finite_of_finrank_pos (by rw [finrank_realH1_torus2]; norm_num)
      have h1 : Module.finrank ℝ meridianLine = 1 := finrank_span_singleton meridian_ne_zero
      have hV2 : Module.finrank ℝ V = 2 := by
        have := Submodule.finrank_lt_finrank_of_lt hlt
        have := (Submodule.finrank_le V).trans_eq finrank_realH1_torus2
        omega
      have hT : V = ⊤ := Submodule.eq_top_of_finrank_eq (hV2.trans finrank_realH1_torus2.symm)
      obtain ⟨c, d, hc, hd, hne0⟩ := exists_crossing_ne_zero torusData.K torusData.faces
        torusData.manifold torusData.coords torusData.angle torusData.orientation torusData.positive
      exact hne0 (hV c hc d hd (hT ▸ Submodule.mem_top) (hT ▸ Submodule.mem_top))

end Torus

end PLExtendedSurfaceModel
