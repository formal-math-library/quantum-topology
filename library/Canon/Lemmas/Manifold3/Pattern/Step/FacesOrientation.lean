/-
The orientations of the bent surfaces along the two sides of an edge.
-/
import Canon.Lemmas.Kleinian.Gluing.Pairing.SideVolume
import Canon.Lemmas.Manifold3.Pattern.Step.FacesMatched
import Canon.Lemmas.Manifold3.Pattern.Step.SignTransport

/-!
# Opposite orientations along an edge

On the planes of the two sides of an edge, matched by the correspondence of faces, a triangle with
a new face has opposite orientations.  The new faces are linked by orthogonality and there is a
triangle among the planes, so this is what reverses all cells of the two bent surfaces.

## Main results

* `Manifold3.Pattern.TreeOfPieces.Across.vol4_mul_neg`: opposite triangles.
* `Manifold3.Pattern.TreeOfPieces.reflTransGen_classPlanes`: the new faces are linked.
* `Manifold3.Pattern.TreeOfPieces.exists_triangle_classPlanes`: there is a triangle.
-/

attribute [-simp] CoxeterMatrix.toCoxeterSystem_simple

open Set Hyperbolic Hyperbolic.UpperHalfSpace CoxeterExtension Kleinian.Gluing

noncomputable section

namespace Manifold3.Pattern

/-- Three orthogonal planes with opposite signs have opposite volumes with the base point. -/
theorem vol4_mul_neg_of_tripleSign {u v w u' v' w' : Wall} (huv : u.inner v = 0)
    (hvw : v.inner w = 0) (hwu : w.inner u = 0) (huv' : u'.inner v' = 0) (hvw' : v'.inner w' = 0)
    (hwu' : w'.inner u' = 0) (h : tripleSign u' v' w' = -tripleSign u v w) :
    Pairing.vol4 u.normalVector v.normalVector w.normalVector (toHyperboloid basePoint) *
      Pairing.vol4 u'.normalVector v'.normalVector w'.normalVector (toHyperboloid basePoint)
        < 0 := by
  show volumeWith u v w _ * volumeWith u' v' w' _ < 0
  have hne : lorentz (toHyperboloid basePoint) (toHyperboloid basePoint) < 0 := by
    rw [lorentz_toHyperboloid_self]; norm_num
  rw [tripleSign_eq_neg_sign, tripleSign_eq_neg_sign, neg_neg] at h
  rcases lt_or_gt_of_ne (volumeWith_ne_zero huv hvw hwu hne) with h₁ | h₁ <;>
    rcases lt_or_gt_of_ne (volumeWith_ne_zero huv' hvw' hwu' hne) with h₂ | h₂
  · simp [sign_neg h₁, sign_neg h₂] at h
  · exact mul_neg_of_neg_of_pos h₁ h₂
  · exact mul_neg_of_pos_of_neg h₁ h₂
  · simp [sign_pos h₁, sign_pos h₂] at h

namespace TreeOfPieces

variable {G F V K N : Type} [Group G] [MulAction G F] {D : SimpleGraph F}
  {σ : F → F → F → SignType} [MulAction G V] [MulAction G K] [MulAction G N]
  {𝒯 : TreeOfPieces G D σ V K N}
  (R : ∀ x, Realisation (MulAction.stabilizer G x) (𝒯.childGraph x) (𝒯.childSign x))
  {x y x' y' : V} {g : G}

/-- Opposite triangles at a new face have opposite volumes. -/
theorem Across.vol4_mul_neg {a b c : 𝒯.Child x} {a' b' c' : 𝒯.Child x'} (hx : g • x' = y)
    (hy : g • y' = x) (ha : 𝒯.Across y g a a') (hb : 𝒯.Across y g b b') (hc : 𝒯.Across y g c c')
    (hA : a ∈ 𝒯.edgeFaces x y) (hab : ((R x).wall a).inner ((R x).wall b) = 0)
    (hbc : ((R x).wall b).inner ((R x).wall c) = 0)
    (hca : ((R x).wall c).inner ((R x).wall a) = 0) :
    Pairing.vol4 ((R x).wall a).normalVector ((R x).wall b).normalVector
        ((R x).wall c).normalVector (toHyperboloid basePoint) *
      Pairing.vol4 ((R x').wall a').normalVector ((R x').wall b').normalVector
        ((R x').wall c').normalVector (toHyperboloid basePoint) < 0 := by
  have dab := ((R x).inner_wall_eq_zero_iff a b).1 hab
  have dbc := ((R x).inner_wall_eq_zero_iff b c).1 hbc
  have dca := ((R x).inner_wall_eq_zero_iff c a).1 hca
  exact vol4_mul_neg_of_tripleSign hab hbc hca
    ((R x').inner_eq_zero _ _ ((ha.adj_iff hx hy hb).1 dab))
    ((R x').inner_eq_zero _ _ ((hb.adj_iff hx hy hc).1 dbc))
    ((R x').inner_eq_zero _ _ ((hc.adj_iff hx hy ha).1 dca))
    (ha.tripleSign_eq_neg R hx hy hb hc dab dbc dca (.inl hA))

/-- **The new faces of an edge are linked by orthogonality.** -/
theorem reflTransGen_classPlanes {u v : classPlanes R x y} (hu : u.1 ∈ 𝒯.edgeFaces x y)
    (hv : v.1 ∈ 𝒯.edgeFaces x y) :
    Relation.ReflTransGen
      (fun a b => b ∈ (Subtype.val ⁻¹' 𝒯.edgeFaces x y : Set (classPlanes R x y)) ∧
        Pairing.IsOrth ((R x).walls.restrict (classPlanes R x y)) a b) u v := by
  obtain ⟨u, hu'⟩ := u
  obtain ⟨v, hv'⟩ := v
  replace hu : u ∈ 𝒯.edgeFaces x y := hu
  replace hv : v ∈ 𝒯.edgeFaces x y := hv
  have h := 𝒯.reflTransGen_edgeFaces (R x) y hu hv
  suffices key : ∀ c, Relation.ReflTransGen
      (fun c d => ((R x).walls.wall c).inner ((R x).walls.wall d) = 0 ∧ c ∈ 𝒯.edgeFaces x y) c v →
      ∃ hc : c ∈ 𝒯.edgeFaces x y, Relation.ReflTransGen
        (fun a b => b ∈ (Subtype.val ⁻¹' 𝒯.edgeFaces x y : Set (classPlanes R x y)) ∧
          Pairing.IsOrth ((R x).walls.restrict (classPlanes R x y)) a b)
        ⟨c, .inl hc⟩ ⟨v, hv'⟩ from (key u h).2
  intro c hc
  induction hc using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨hv, .refl⟩
  | @head a b hab _ ih =>
    obtain ⟨hb, ih⟩ := ih
    exact ⟨hab.2,
      Relation.ReflTransGen.head (b := (⟨b, .inl hb⟩ : classPlanes R x y)) ⟨hb, hab.1⟩ ih⟩

/-- **An edge has a triangle with a new face.** -/
theorem exists_triangle_classPlanes (hxy : 𝒯.T.Adj x y) :
    ∃ u v w : classPlanes R x y, u.1 ∈ 𝒯.edgeFaces x y ∧
      Pairing.IsOrth ((R x).walls.restrict (classPlanes R x y)) u v ∧
      Pairing.IsOrth ((R x).walls.restrict (classPlanes R x y)) v w ∧
      Pairing.IsOrth ((R x).walls.restrict (classPlanes R x y)) w u := by
  obtain ⟨n, a, b, he, hna, hab, hbn⟩ := 𝒯.exists_triangle x y hxy
  have hn : 𝒯.vertexOf (.inr n) = x := congrArg Prod.fst he
  let u : 𝒯.Child x := ⟨.inr n, hn⟩
  let v : 𝒯.Child x := ⟨a, (𝒯.adj'_vertex hna).symm.trans hn⟩
  let w : 𝒯.Child x := ⟨b, (𝒯.adj'_vertex hbn).trans hn⟩
  have hu : u ∈ 𝒯.edgeFaces x y := ⟨n, rfl, he⟩
  exact ⟨⟨u, .inl hu⟩, ⟨v, mem_classPlanes_of_adj R hu hna⟩,
    ⟨w, mem_classPlanes_of_adj R hu hbn.symm⟩, hu, (R x).inner_eq_zero u v hna,
    (R x).inner_eq_zero v w hab, (R x).inner_eq_zero w u hbn⟩

namespace Representatives

variable {I J : Type} (r : 𝒯.Representatives I J)

/-- Opposite triangles along a representative edge and its partner. -/
theorem vol4_mul_neg (j : J)
    (u v w : classPlanes R (r.vert (r.piece j)) (r.edge j).2)
    (hu : u.1 ∈ 𝒯.edgeFaces _ (r.edge j).2)
    (huv : Pairing.IsOrth ((R _).walls.restrict (classPlanes R _ (r.edge j).2)) u v)
    (hvw : Pairing.IsOrth ((R _).walls.restrict (classPlanes R _ (r.edge j).2)) v w)
    (hwu : Pairing.IsOrth ((R _).walls.restrict (classPlanes R _ (r.edge j).2)) w u) :
    Pairing.vol4 ((R _).wall u.1).normalVector ((R _).wall v.1).normalVector
        ((R _).wall w.1).normalVector (toHyperboloid basePoint) *
      Pairing.vol4 ((R _).wall (r.facesEquiv R j u).1).normalVector
        ((R _).wall (r.facesEquiv R j v).1).normalVector
        ((R _).wall (r.facesEquiv R j w).1).normalVector (toHyperboloid basePoint) < 0 :=
  have hacr := fun a => across_facesEquiv R (r.adj_vert j) (r.adj_vert (r.τ j))
    (r.move_smul_vert j) (r.move_smul_snd j) a
  (hacr u).vol4_mul_neg R (r.move_smul_vert j) (r.move_smul_snd j) (hacr v) (hacr w) hu huv hvw hwu

end Representatives

end TreeOfPieces

end Manifold3.Pattern

end
