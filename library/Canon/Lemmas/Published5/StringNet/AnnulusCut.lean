import Canon.Lemmas.Published5.StringNet.AnnulusEquiv

/-!
# String nets on the annulus, cut along a radius

The string-net space of the annulus between two boundary values on the circle is the space of
morphisms between their colours in the category of cut nets. The isomorphism rotates a graph a
little, so that its boundary points are off the base point, and cuts it along the radius there. It
does not depend on the rotation.

## Main definitions and results

* `Published5.StringNet.cutEquiv`: the isomorphism for a given rotation.
* `Published5.StringNet.cutEquiv_eq`: it does not depend on the rotation.
-/

open CategoryTheory MonoidalCategory Autonomous Set Topology TensorCat
open BordismPresentation.StringNet BordismPresentation.StringNets FurtherTheorems.AnnularNets

universe w v u

namespace Published5.StringNet

/-- The objects at the points of a boundary value, in their order. -/
def CircleValue.colours {C : Type u} (V : CircleValue C) : List C :=
  V.points.map Prod.snd

/-- The line of a rotated boundary value. -/
theorem downLine_shift {C : Type u} (V : CircleValue C) {δ : ℝ}
    (h : ∀ x ∈ V.points, x.1 + δ ∈ Ioo (0 : ℝ) 1) :
    downLine (V.shift δ h).points = downLine V.points := by
  simp [CircleValue.shift, downLine]

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The product of the colours of a rotated boundary value. -/
theorem lineObj_shift (V : CircleValue C) {δ : ℝ}
    (h : ∀ x ∈ V.points, x.1 + δ ∈ Ioo (0 : ℝ) 1) :
    lineObj (downLine (V.shift δ h).points) = listObj (fun X => X) V.colours := by
  rw [lineObj_downLine]
  simp [CirclePoints.colours, CircleValue.colours, CircleValue.shift, Function.comp_def]

/-- A rotated column. -/
theorem rotation_comp_patch (δ a b s t : ℝ) :
    rotation δ ∘ patch a b s t = patch (a + δ) (b + δ) s t := by
  funext z
  rw [Function.comp_apply, patch_apply, rotation_proj, patch_apply]
  congr 1
  apply Complex.ext <;> simp
  ring

variable [PivotalCategoryB C]

/-- The value of a rotated column. -/
theorem isSquareValue_rotation {G : GraphData C Cylinder} {a b s t : ℝ}
    {w r u l : List (C × Bool)} {c : 𝟙_ C ⟶ lineObj (w ++ (r ++ (u ++ l)))} (δ : ℝ)
    (H : IsSquareValue G (patch a b s t) w r u l c) :
    IsSquareValue (mapData (rotation δ) G) (patch (a + δ) (b + δ) s t) w r u l c := by
  obtain ⟨Lb, Lr, Lt, Ll, hs, eb, er, et, el, hv⟩ := H
  rw [← rotation_comp_patch]
  exact ⟨Lb, Lr, Lt, Ll, hs, eb, er, et, el, HasValue.mapData (rotation δ).injective hv⟩

/-- The values of two rotated columns. -/
def rotateCut {G : GraphData C Cylinder} {V W : List (C × Bool)} {a b : ℝ} (δ : ℝ)
    (K : Cut G V W a b) : Cut (mapData (rotation δ) G) V W (a + δ) (b + δ) :=
  { K with
    isValue₁ := isSquareValue_rotation δ K.isValue₁
    isValue₂ := add_right_comm a δ 1 ▸ isSquareValue_rotation δ K.isValue₂ }

/-- The rotations by two angles. -/
theorem rotation_comp_rotation (δ δ' : ℝ) : rotation (δ' - δ) ∘ rotation δ = rotation δ' := by
  funext x
  refine Prod.ext ?_ rfl
  change x.1 + (δ : AddCircle (1 : ℝ)) + ((δ' - δ : ℝ) : AddCircle (1 : ℝ)) =
    x.1 + (δ' : AddCircle (1 : ℝ))
  rw [AddCircle.coe_sub]
  abel

omit [PivotalCategoryB C] in
/-- The object of the strands at the points of a boundary value. -/
theorem lineObj_points (V : CircleValue C) :
    lineObj (downLine V.points) = listObj (fun X => X) V.colours := by
  rw [← lineObj_map_true, CircleValue.colours, List.map_map]
  rfl

variable (k : Type w) [Field k] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] (hC : IsUnitCentral C) {V W : CircleValue C} {δ : ℝ}

/-- **Cutting along a radius**, for a given rotation that moves the boundary points off the base
point. -/
noncomputable def cutEquiv (hV : ∀ x ∈ V.points, x.1 + δ ∈ Ioo (0 : ℝ) 1)
    (hW : ∀ x ∈ W.points, x.1 + δ ∈ Ioo (0 : ℝ) 1) :
    AnnulusSpace k V W ≃ₗ[k] Tube.Hom k (listObj (fun X => X) V.colours)
      (listObj (fun X => X) W.colours) :=
  (annulusEquiv k hV hW).trans ((LinearEquiv.ofBijective (toTube k hC)
    (toTube_bijective k hC)).trans (homCast k (lineObj_shift V hV) (lineObj_shift W hW)))

/-- The image of a graph, from the class of the rotated graph. -/
theorem cutEquiv_mk' (hV : ∀ x ∈ V.points, x.1 + δ ∈ Ioo (0 : ℝ) 1)
    (hW : ∀ x ∈ W.points, x.1 + δ ∈ Ioo (0 : ℝ) 1) (N : AnnulusGraph V W) :
    cutEquiv k hC hV hW (SpaceWithLegs.mk k N) = homCast k (lineObj_shift V hV) (lineObj_shift W hW)
      (toTube k hC (NetHom.mk k (netEquiv δ hV hW N))) :=
  congrArg (fun x => homCast k (lineObj_shift V hV) (lineObj_shift W hW) (toTube k hC x))
    (annulusEquiv_mk k hV hW N)

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The class of two columns for equal lines. -/
theorem exists_cut_cast {G : GraphData C Cylinder} {T T' B B' : List (C × Bool)} {a b : ℝ}
    (eT : T = T') (eB : B = B') (K : Cut G T B a b) {X Y : C} (hX : lineObj T = X)
    (hY : lineObj B = Y) (hX' : lineObj T' = X) (hY' : lineObj B' = Y) :
    ∃ K' : Cut G T' B' a b, homCast k hX' hY' (K'.cls k) = homCast k hX hY (K.cls k) := by
  subst eT eB
  exact ⟨K, rfl⟩

variable {k} in
/-- The image of a graph, from two columns of the rotated graph. -/
theorem cutEquiv_mk (hV : ∀ x ∈ V.points, x.1 + δ ∈ Ioo (0 : ℝ) 1)
    (hW : ∀ x ∈ W.points, x.1 + δ ∈ Ioo (0 : ℝ) 1) {N : AnnulusGraph V W} {a b : ℝ} (h0 : 0 < a)
    (h1 : a < 1) (hab : a < b) (hb : b < a + 1) (hVa : ∀ x ∈ V.points, a < x.1 + δ)
    (hWa : ∀ x ∈ W.points, a < x.1 + δ)
    (K : Cut (mapData (rotation δ) N.toGraphData) (downLine V.points) (downLine W.points) a b) :
    cutEquiv k hC hV hW (SpaceWithLegs.mk k N) =
      homCast k (lineObj_points V) (lineObj_points W) (K.cls k) := by
  obtain ⟨K', hK'⟩ := exists_cut_cast k (downLine_shift V hV).symm (downLine_shift W hW).symm K
    (lineObj_points V) (lineObj_points W) (lineObj_shift V hV) (lineObj_shift W hW)
  rw [← hK']
  exact (cutEquiv_mk' k hC hV hW N).trans (congrArg _ (toTube_mk hC _
    ⟨a, b, K', ⟨h0, h1, List.forall_mem_map.2 hVa, List.forall_mem_map.2 hWa⟩, hab, hb, rfl⟩))

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The class of two columns after another rotation. -/
theorem exists_rotateCut {G : GraphData C Cylinder} {T B : List (C × Bool)} {a b : ℝ} (δ' : ℝ)
    (K : Cut (mapData (rotation δ) G) T B a b) :
    ∃ K' : Cut (mapData (rotation δ') G) T B (a + (δ' - δ)) (b + (δ' - δ)),
      K'.cls k = K.cls k := by
  rw [← rotation_comp_rotation δ δ']
  exact ⟨rotateCut (δ' - δ) K, rfl⟩

/-- **The rotation does not matter.** -/
theorem cutEquiv_eq {δ' : ℝ} (hV : ∀ x ∈ V.points, x.1 + δ ∈ Ioo (0 : ℝ) 1)
    (hW : ∀ x ∈ W.points, x.1 + δ ∈ Ioo (0 : ℝ) 1) (hV' : ∀ x ∈ V.points, x.1 + δ' ∈ Ioo (0 : ℝ) 1)
    (hW' : ∀ x ∈ W.points, x.1 + δ' ∈ Ioo (0 : ℝ) 1) (h : δ ∈ Ioo (0 : ℝ) 1)
    (h' : δ' ∈ Ioo (0 : ℝ) 1) : cutEquiv k hC hV hW = cutEquiv k hC hV' hW' := by
  refine LinearEquiv.toLinearMap_injective (Submodule.linearMap_qext _
    (Finsupp.lhom_ext' fun N => LinearMap.ext_ring ?_))
  change cutEquiv k hC hV hW (SpaceWithLegs.mk k N) = cutEquiv k hC hV' hW' (SpaceWithLegs.mk k N)
  obtain ⟨β, hαβ, hβ⟩ := exists_between (max_lt h.1 (sub_lt_self δ h'.1))
  have hα := le_max_left 0 (δ - δ')
  have hα' := le_max_right 0 (δ - δ')
  set α := max 0 (δ - δ')
  have hb : ∀ U : CircleValue C, ∀ x ∈ U.points, β < x.1 + δ := fun U x hx => by
    linarith [(U.mem x hx).1]
  obtain ⟨B, hB, hcut⟩ := (netEquiv δ hV hW N).exists_cut hC hα
    (show α < α + (β - α) / 3 by linarith) (show α + (β - α) / 3 < β - (β - α) / 3 by linarith)
    (show β - (β - α) / 3 < β by linarith) ⟨by linarith, by linarith [h.2],
      List.forall_mem_map.2 (hb V), List.forall_mem_map.2 (hb W)⟩
  obtain ⟨a, ha, haB⟩ :=
    ((Ioo_infinite (show α < α + (β - α) / 3 by linarith)).sdiff hB).nonempty
  obtain ⟨b, hb', hbB⟩ :=
    ((Ioo_infinite (show β - (β - α) / 3 < β by linarith)).sdiff hB).nonempty
  obtain ⟨K⟩ := hcut a b haB hbB ha hb'
  obtain ⟨K, -⟩ := exists_cut_cast k (downLine_shift V hV) (downLine_shift W hW) K rfl rfl
    (congrArg lineObj (downLine_shift V hV).symm) (congrArg lineObj (downLine_shift W hW).symm)
  have h1 := ha.1
  have h2 := ha.2
  have h3 := hb'.1
  have h4 := hb'.2
  have h5 := h.2
  have h6 := h'.2
  obtain ⟨K', hK'⟩ := exists_rotateCut k δ' K
  rw [cutEquiv_mk hC hV hW (by linarith) (by linarith) (by linarith) (by linarith)
    (fun x hx => by linarith [hb V x hx]) (fun x hx => by linarith [hb W x hx]) K, ← hK',
    cutEquiv_mk hC hV' hW' (by linarith) (by linarith) (by linarith) (by linarith)
    (fun x hx => by linarith [hb V x hx]) (fun x hx => by linarith [hb W x hx]) K']

end Published5.StringNet
