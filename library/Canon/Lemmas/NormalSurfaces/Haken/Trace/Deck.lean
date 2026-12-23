/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Covering.SemilocallySimplyConnected
import Canon.Lemmas.NormalSurfaces.Haken.Normalise
import Canon.Lemmas.NormalSurfaces.Haken.Trace.Position
import Canon.Lemmas.Topology.TetrahedralGluing.Hausdorff
import Canon.Lemmas.Topology.TetrahedralGluing.Interiors
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Convex.Contractible

/-!
# The translations of a gluing in its fundamental group

A point of a tetrahedron gets a place in the fundamental group: a chosen path to its image,
followed back inside the tetrahedron to the centre and from there to the base point.  Two points
with one image differ by the quotient of their places, which is constant on each face and near
each pair, and so the translations of the faces come from positions of the edges.

* `NormalSurfaces.Haken.gluedPoint`: the mate of a point of a face.
* `NormalSurfaces.Haken.place`, `shift`, `pathClass`: places, their quotients, classes of paths.
* `NormalSurfaces.Haken.faceTranslation`: the translation of a face.
* `NormalSurfaces.Haken.isEdgePlaced_faceTranslation`: it comes from positions of the edges.

This file contains lemmas and auxiliary definitions only.
-/

open Filter Set Topology TetrahedralGluing

namespace NormalSurfaces.Haken

variable {τ : Type} {g : TetrahedralGluing τ}

/-- The mate of a point of a face in the partner tetrahedron. -/
def gluedPoint (g : TetrahedralGluing τ) (f : τ × Fin 4) (z : stdSimplex ℝ (Fin 4)) :
    Σ _ : τ, stdSimplex ℝ (Fin 4) :=
  ⟨(g.partner f).1, relabelPoint (g.vertexMap f)⁻¹ z⟩

/-- A point of a face is glued to its mate. -/
theorem mk_gluedPoint {f : τ × Fin 4} {z : stdSimplex ℝ (Fin 4)}
    (hz : (z : Fin 4 → ℝ) f.2 = 0) :
    Quot.mk g.Glued ⟨f.1, z⟩ = Quot.mk g.Glued (gluedPoint g f z) :=
  Quot.sound ⟨f.2, hz, rfl, fun c => by simp [gluedPoint]⟩

/-- The mate lies on the partner face. -/
theorem gluedPoint_apply_face {f : τ × Fin 4} {z : stdSimplex ℝ (Fin 4)}
    (hz : (z : Fin 4 → ℝ) f.2 = 0) :
    ((gluedPoint g f z).2 : Fin 4 → ℝ) (g.partner f).2 = 0 := by
  rw [← g.vertexMap_self f]
  simpa [gluedPoint] using hz

/-- Moving a point of a face to the partner and back does nothing. -/
theorem gluedPoint_gluedPoint (f : τ × Fin 4) (z : stdSimplex ℝ (Fin 4)) :
    gluedPoint g (g.partner f) (gluedPoint g f z).2 = ⟨f.1, z⟩ := by
  refine Sigma.ext (congrArg Prod.fst (g.partner_partner f)) (heq_of_eq ?_)
  ext c
  simp [gluedPoint, g.vertexMap_partner]

/-- Taking the mate is continuous. -/
theorem continuous_gluedPoint (g : TetrahedralGluing τ) (f : τ × Fin 4) :
    Continuous (gluedPoint g f) :=
  (continuous_sigmaMk (σ := fun _ : τ => stdSimplex ℝ (Fin 4))).comp (continuous_relabelPoint _)

/-- The other point over the image of a point inside a face is its mate. -/
theorem eq_or_eq_gluedPoint {f : τ × Fin 4} {z : stdSimplex ℝ (Fin 4)}
    (hz : ∀ c, (z : Fin 4 → ℝ) c = 0 ↔ c = f.2) {q : Σ _ : τ, stdSimplex ℝ (Fin 4)}
    (h : Quot.mk g.Glued ⟨f.1, z⟩ = Quot.mk g.Glued q) :
    q = ⟨f.1, z⟩ ∨ q = gluedPoint g f z := by
  refine mem_of_mk_eq (S := {⟨f.1, z⟩, gluedPoint g f z}) ?_ (Or.inl rfl) h
  rintro p (rfl | rfl) q' hq'
  · exact Or.inr (eq_of_glued_of_unique (fun c => (hz c).1) hq')
  · refine Or.inl ((eq_of_glued_of_unique (a := (g.partner f).2) (fun c hc => ?_) hq').trans
      (gluedPoint_gluedPoint f z))
    rw [← g.vertexMap_self f, ← (hz ((g.vertexMap f)⁻¹ c)).1 (by simpa [gluedPoint] using hc)]
    simp

/-- The coordinates of a point of an edge. -/
theorem edgeParam_apply (x y c : Fin 4) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    (edgeParam x y s : Fin 4 → ℝ) c =
      (1 - s) * (if c = x then 1 else 0) + s * (if c = y then 1 else 0) := by
  show ((1 - (projIcc 0 1 zero_le_one s : ℝ)) • (Pi.single x 1 : Fin 4 → ℝ) +
    (projIcc 0 1 zero_le_one s : ℝ) • (Pi.single y 1 : Fin 4 → ℝ)) c = _
  rw [projIcc_of_mem zero_le_one hs]
  simp [Pi.single_apply]

/-- Finitely many points have a given image. -/
theorem finite_fibre [Finite τ] (g : TetrahedralGluing τ) (x : g.space) :
    (Quot.mk g.Glued ⁻¹' {x}).Finite := by
  induction x using Quot.ind with
  | mk p =>
    refine (finite_range fun d : τ × Equiv.Perm (Fin 4) =>
      (⟨d.1, relabelPoint d.2⁻¹ p.2⟩ : Σ _ : τ, stdSimplex ℝ (Fin 4))).subset fun q hq => ?_
    obtain ⟨e, Z, -, -, he⟩ := g.exists_isLinkedBy (show Quot.mk g.Glued q = _ from hq).symm
    exact ⟨(q.1, e), Sigma.ext rfl (heq_of_eq he.symm)⟩

section Places

variable [PathConnectedSpace g.space]

/-- A tetrahedron is contractible. -/
theorem contractibleSpace_tetrahedron : ContractibleSpace (stdSimplex ℝ (Fin 4)) :=
  (convex_stdSimplex ℝ (Fin 4)).contractibleSpace ⟨_, single_mem_stdSimplex ℝ 0⟩

variable (x₀ : g.space)

/-- The path from the base point to the centre of a tetrahedron and on to one of its points. -/
noncomputable def centreRay (a : Σ _ : τ, stdSimplex ℝ (Fin 4)) :
    Path x₀ (Quot.mk g.Glued a) :=
  (PathConnectedSpace.somePath x₀ (Quot.mk g.Glued ⟨a.1, stdSimplex.barycenter⟩)).trans
    ((PathConnectedSpace.somePath stdSimplex.barycenter a.2).map
      (f := fun p => Quot.mk g.Glued ⟨a.1, p⟩) (continuous_quot_mk.comp continuous_sigmaMk))

/-- The place of a point of a tetrahedron in the fundamental group. -/
noncomputable def place (a : Σ _ : τ, stdSimplex ℝ (Fin 4)) : FundamentalGroup g.space x₀ :=
  FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
    ((PathConnectedSpace.somePath x₀ (Quot.mk g.Glued a)).trans (centreRay x₀ a).symm))

/-- The class of a path, closed up by the chosen paths to its ends and reversed. -/
noncomputable def pathClass {x y : g.space} (γ : Path x y) : FundamentalGroup g.space x₀ :=
  FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
    ((PathConnectedSpace.somePath x₀ y).trans
      (γ.symm.trans (PathConnectedSpace.somePath x₀ x).symm)))

/-- The translation from one point over an image to another. -/
noncomputable def shift (a b : Σ _ : τ, stdSimplex ℝ (Fin 4)) : FundamentalGroup g.space x₀ :=
  place x₀ a * (place x₀ b)⁻¹

/-- Homotopic paths have one class. -/
theorem pathClass_homotopic {x y : g.space} {γ γ' : Path x y} (h : γ.Homotopic γ') :
    pathClass x₀ γ = pathClass x₀ γ' := by
  unfold pathClass
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
    Path.Homotopic.Quotient.eq.mpr h]

/-- The class of a composite path is the product. -/
theorem pathClass_trans {x y z : g.space} (γ : Path x y) (γ' : Path y z) :
    pathClass x₀ (γ.trans γ') = pathClass x₀ γ * pathClass x₀ γ' := by
  rw [FundamentalGroup.mul_def]
  simp only [pathClass, FundamentalGroup.fromPath, FundamentalGroup.fromArrow, Path.trans_symm,
    Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm]
  rw [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_assoc,
    Path.Homotopic.Quotient.trans_assoc, ← Path.Homotopic.Quotient.trans_assoc
      (Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath x₀ y)).symm,
    Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans]

/-- A loop with trivial class is null. -/
theorem homotopic_refl_of_pathClass_eq_one {x : g.space} {γ : Path x x}
    (h : pathClass x₀ γ = 1) : γ.Homotopic (Path.refl x) := by
  refine Path.Homotopic.Quotient.eq.mp ?_
  rw [FundamentalGroup.one_def] at h
  simp only [pathClass, FundamentalGroup.fromPath, FundamentalGroup.fromArrow,
    Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm] at h
  generalize Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath x₀ x) = P at h
  rw [Path.Homotopic.Quotient.mk_refl]
  generalize Path.Homotopic.Quotient.mk γ = Γ at h ⊢
  have h1 : Γ.symm = Path.Homotopic.Quotient.refl x := by
    calc Γ.symm = (P.symm.trans (P.trans (Γ.symm.trans P.symm))).trans P := by
          rw [← Path.Homotopic.Quotient.trans_assoc P.symm, Path.Homotopic.Quotient.symm_trans,
            Path.Homotopic.Quotient.refl_trans, Path.Homotopic.Quotient.trans_assoc,
            Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.trans_refl]
      _ = _ := by
          rw [h, Path.Homotopic.Quotient.trans_refl, Path.Homotopic.Quotient.symm_trans]
  calc Γ = Γ.trans Γ.symm := by rw [h1, Path.Homotopic.Quotient.trans_refl]
    _ = _ := Path.Homotopic.Quotient.trans_symm _

/-- A path inside one tetrahedron has trivial translation between the places of its ends. -/
theorem place_mul_pathClass {t : τ} {z z' : stdSimplex ℝ (Fin 4)} (δ : Path z z') :
    place x₀ ⟨t, z⟩ * pathClass x₀ (δ.map (f := fun p => Quot.mk g.Glued ⟨t, p⟩)
      (continuous_quot_mk.comp continuous_sigmaMk)) = place x₀ ⟨t, z'⟩ := by
  have hc : Continuous fun p : stdSimplex ℝ (Fin 4) => Quot.mk g.Glued ⟨t, p⟩ :=
    continuous_quot_mk.comp continuous_sigmaMk
  have := contractibleSpace_tetrahedron
  have hh : Path.Homotopic (((PathConnectedSpace.somePath stdSimplex.barycenter z').trans
      δ.symm).map hc) ((PathConnectedSpace.somePath stdSimplex.barycenter z).map hc) :=
    (SimplyConnectedSpace.paths_homotopic _ _).map ⟨_, hc⟩
  rw [FundamentalGroup.mul_def]
  simp only [place, pathClass, centreRay, FundamentalGroup.fromPath, FundamentalGroup.fromArrow,
    Path.trans_symm, Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm]
  rw [← Path.Homotopic.Quotient.mk_symm
      ((PathConnectedSpace.somePath stdSimplex.barycenter z).map _),
    ← Path.Homotopic.Quotient.eq.mpr (Path.Homotopic.symm₂ hh), Path.map_trans, ← Path.map_symm,
    Path.trans_symm, Path.symm_symm, Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.mk_symm]
  simp only [Path.Homotopic.Quotient.trans_assoc]
  rw [← Path.Homotopic.Quotient.trans_assoc
      (Path.Homotopic.Quotient.symm (Path.Homotopic.Quotient.mk _)) (Path.Homotopic.Quotient.mk _),
    Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans,
    ← Path.Homotopic.Quotient.trans_assoc
      (Path.Homotopic.Quotient.symm (Path.Homotopic.Quotient.mk _)) (Path.Homotopic.Quotient.mk _),
    Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans]

/-- The translation is constant along a path of mates. -/
theorem shift_eq_of_paths {t t' : τ} {z z' : stdSimplex ℝ (Fin 4)}
    {w w' : stdSimplex ℝ (Fin 4)} (δ : Path z z') (δ' : Path w w')
    (h : ∀ s, Quot.mk g.Glued ⟨t, δ s⟩ = Quot.mk g.Glued ⟨t', δ' s⟩) :
    shift x₀ ⟨t, z⟩ ⟨t', w⟩ = shift x₀ ⟨t, z'⟩ ⟨t', w'⟩ := by
  have hc : ∀ t : τ, Continuous fun p : stdSimplex ℝ (Fin 4) => Quot.mk g.Glued ⟨t, p⟩ :=
    fun t => continuous_quot_mk.comp continuous_sigmaMk
  have key : ∀ {u v u' v' : g.space} (γ : Path u v) (γ' : Path u' v'), (∀ s, γ s = γ' s) →
      pathClass x₀ γ = pathClass x₀ γ' := by
    intro u v u' v' γ γ' e
    obtain rfl : u = u' := by rw [← γ.source, e, γ'.source]
    obtain rfl : v = v' := by rw [← γ.target, e, γ'.target]
    rw [show γ = γ' from Path.ext (funext e)]
  unfold shift
  rw [← place_mul_pathClass x₀ (t := t) δ, ← place_mul_pathClass x₀ (t := t') δ',
    key (δ.map (hc t)) (δ'.map (hc t')) h]
  group

/-- The centre of a face. -/
noncomputable def faceCentre (a : Fin 4) : stdSimplex ℝ (Fin 4) :=
  ⟨fun c => if c = a then 0 else 1 / 3, fun c => by dsimp only; split_ifs <;> norm_num, by
    rw [Fin.sum_univ_four]
    fin_cases a <;> norm_num [Fin.ext_iff]⟩

/-- The centre of a face lies on it. -/
theorem faceCentre_apply_self (a : Fin 4) : (faceCentre a : Fin 4 → ℝ) a = 0 :=
  if_pos rfl

/-- The translation of a face. -/
noncomputable def faceTranslation (f : τ × Fin 4) : FundamentalGroup g.space x₀ :=
  shift x₀ ⟨f.1, faceCentre f.2⟩ (gluedPoint g f (faceCentre f.2))

/-- A point of a face and its mate differ by the translation of the face. -/
theorem shift_gluedPoint {f : τ × Fin 4} {z : stdSimplex ℝ (Fin 4)}
    (hz : (z : Fin 4 → ℝ) f.2 = 0) :
    shift x₀ ⟨f.1, z⟩ (gluedPoint g f z) = faceTranslation x₀ f := by
  have hconv : Convex ℝ (stdSimplex ℝ (Fin 4) ∩ {w : Fin 4 → ℝ | w f.2 = 0}) :=
    (convex_stdSimplex ℝ _).inter (convex_hyperplane (LinearMap.proj f.2).isLinear _)
  have hj := (hconv.isPathConnected ⟨(z : Fin 4 → ℝ), z.2, hz⟩).joinedIn
    (faceCentre f.2 : Fin 4 → ℝ) ⟨(faceCentre f.2).2, faceCentre_apply_self _⟩ z ⟨z.2, hz⟩
  obtain ⟨p, hp⟩ := hj
  let δ : Path (faceCentre f.2) z :=
    { toFun := fun s => ⟨p s, (hp s).1⟩
      continuous_toFun := p.continuous.subtype_mk _
      source' := Subtype.ext p.source
      target' := Subtype.ext p.target }
  exact (shift_eq_of_paths x₀ δ (δ.map (continuous_relabelPoint _)) fun s =>
    mk_gluedPoint (hp s).2).symm

/-- **The translations of the faces come from positions of the edges.** -/
theorem isEdgePlaced_faceTranslation : IsEdgePlaced g (faceTranslation x₀) := by
  refine ⟨fun t x y => place x₀ ⟨t, edgeParam x y (1 / 2)⟩, fun t x y => ?_,
    fun f x y _ hx hy => ?_⟩
  · refine congrArg (fun z => place x₀ ⟨t, z⟩) ?_
    ext c
    rw [edgeParam_apply _ _ _ (by norm_num), edgeParam_apply _ _ _ (by norm_num)]
    ring
  · have hz : (edgeParam x y (1 / 2) : Fin 4 → ℝ) f.2 = 0 := by
      rw [edgeParam_apply _ _ _ (by norm_num), if_neg hx, if_neg hy]
      ring
    rw [← shift_gluedPoint x₀ hz, shift]
    congr 3
    refine Sigma.ext rfl (heq_of_eq ?_)
    ext c
    show (relabelPoint (g.vertexMap f)⁻¹ (edgeParam x y (1 / 2)) : Fin 4 → ℝ) c =
      (edgeParam (g.vertexMap f x) (g.vertexMap f y) (1 / 2) : Fin 4 → ℝ) c
    rw [relabelPoint_apply, edgeParam_apply _ _ _ (by norm_num),
      edgeParam_apply _ _ _ (by norm_num)]
    simp [Equiv.Perm.inv_def, Equiv.symm_apply_eq]

/-- Near a point of a tetrahedron there are short paths from it, with trivial translation. -/
theorem eventually_short_path (a : Σ _ : τ, stdSimplex ℝ (Fin 4)) {U : Set g.space}
    (hU : U ∈ 𝓝 (Quot.mk g.Glued a)) :
    ∀ᶠ b in 𝓝 a, ∃ γ : Path (Quot.mk g.Glued a) (Quot.mk g.Glued b),
      (∀ s, γ s ∈ U) ∧ place x₀ a * pathClass x₀ γ = place x₀ b := by
  obtain ⟨t, z⟩ := a
  have hc : Continuous fun p : stdSimplex ℝ (Fin 4) => Quot.mk g.Glued ⟨t, p⟩ :=
    continuous_quot_mk.comp continuous_sigmaMk
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (hc.continuousAt.preimage_mem_nhds hU)
  have hconv : Convex ℝ (stdSimplex ℝ (Fin 4) ∩ Metric.ball (z : Fin 4 → ℝ) r) :=
    (convex_stdSimplex ℝ _).inter (convex_ball _ _)
  rw [Sigma.nhds_mk, eventually_map]
  filter_upwards [Metric.ball_mem_nhds z hr] with z' hz'
  obtain ⟨p, hp⟩ := (hconv.isPathConnected ⟨_, z.2, Metric.mem_ball_self hr⟩).joinedIn
    (z : Fin 4 → ℝ) ⟨z.2, Metric.mem_ball_self hr⟩ z' ⟨z'.2, hz'⟩
  let δ : Path z z' :=
    { toFun := fun s => ⟨p s, (hp s).1⟩
      continuous_toFun := p.continuous.subtype_mk _
      source' := Subtype.ext p.source
      target' := Subtype.ext p.target }
  exact ⟨δ.map hc, fun s => hball (hp s).2, place_mul_pathClass x₀ δ⟩

/-- The translation is constant near each pair of points with one image. -/
theorem eventually_shift_eq (hs : SemilocallySimplyConnected g.space)
    {a b : Σ _ : τ, stdSimplex ℝ (Fin 4)} (h : Quot.mk g.Glued a = Quot.mk g.Glued b) :
    ∀ᶠ p in 𝓝 a ×ˢ 𝓝 b, Quot.mk g.Glued p.1 = Quot.mk g.Glued p.2 →
      shift x₀ p.1 p.2 = shift x₀ a b := by
  obtain ⟨U, hU, hUs⟩ := hs (Quot.mk g.Glued a)
  filter_upwards [(eventually_short_path x₀ a hU).prod_mk
    (eventually_short_path x₀ b (h ▸ hU))] with p hp e
  obtain ⟨⟨γ, hγ, hγ'⟩, δ, hδ, hδ'⟩ := hp
  have he : pathClass x₀ γ = pathClass x₀ δ := by
    rw [← show pathClass x₀ (δ.cast h e) = pathClass x₀ δ from by
      have : ∀ {u v u' v' : g.space} (hu : u' = u) (hv : v' = v) (δ : Path u v),
          pathClass x₀ (δ.cast hu hv) = pathClass x₀ δ := fun hu hv δ => by
        subst hu hv
        rw [Path.cast_rfl_rfl]
      exact this h e δ]
    exact pathClass_homotopic x₀ (hUs γ _ hγ hδ)
  unfold shift
  rw [← hγ', ← hδ', he]
  group

end Places

end NormalSurfaces.Haken
