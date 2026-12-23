import Canon.QuantumTeichmuller.KnotTriangulations

/-!
# The pair triangulated by an H-triangulation

An ordered triangulation determines the space glued from its tetrahedra and, in it, the set of
points of each of its edges.  So two knots with a one-vertex H-triangulation by the same ordered
triangulation and the same edge have homeomorphic pairs.

## Main results

* `QuantumTeichmuller.OrderedTriangulation.exists_homeomorph_of_isTriangulationOf`: the space.
* `QuantumTeichmuller.OrderedTriangulation.exists_homeomorph_image_carrier`: the pair.
-/

noncomputable section

open TuraevViro
open scoped Manifold

namespace QuantumTeichmuller.OrderedTriangulation

variable {X : OrderedTriangulation} {M M' : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) 1 M] [TopologicalSpace M']
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M'] [IsManifold (𝓡 3) 1 M']
  {o : Manifold.Orientation (𝓡 3) M} {o' : Manifold.Orientation (𝓡 3) M'}
  {S : Set M} {S' : Set M'}
  {T : GluedTetrahedra ↥S} {T' : GluedTetrahedra ↥S'}
  {φ : X.Tet ≃ T.Tet} {φ' : X.Tet ≃ T'.Tet}

/-- A point of a tetrahedron, in the same tetrahedron of another triangulation by the same ordered
triangulation, which has no vertex cut off that the first one has not, as a point of the glued
space. -/
def movePoint (φ : X.Tet ≃ T.Tet) (φ' : X.Tet ≃ T'.Tet)
    (hI' : ∀ t a, T'.ideal (φ' t) a → T.ideal (φ t) a)
    (p : Σ t : T.Tet, truncatedTetrahedron (T.ideal t)) :
    GluedSpace T'.side T'.perm T'.ideal :=
  Quot.mk _ ⟨φ' (φ.symm p.1), ⟨p.2.1, p.2.2.1,
    fun a h => p.2.2.2 a (φ.apply_symm_apply p.1 ▸ hI' _ a h)⟩⟩

/-- The two triangulations by the same ordered triangulation make the same identifications. -/
theorem movePoint_eq_of_glueStep (h : X.IsTriangulationOf o T φ) (h' : X.IsTriangulationOf o' T' φ')
    (hI' : ∀ t a, T'.ideal (φ' t) a → T.ideal (φ t) a)
    {p q : Σ t : T.Tet, truncatedTetrahedron (T.ideal t)}
    (hs : GlueStep T.side T.perm T.ideal p q) :
    movePoint φ φ' hI' p = movePoint φ φ' hI' q := by
  obtain ⟨f, hp, hx, hq, hy⟩ := hs
  obtain ⟨hpart, hperm⟩ := h.1 f
  generalize hu : φ.symm (T.side (f, false)).1 = u at hpart
  generalize hu' : φ.symm (T.side (f, true)).1 = u' at hpart
  generalize hi : (T.side (f, false)).2 = i at hpart hperm hx
  generalize hi' : (T.side (f, true)).2 = i' at hpart hperm
  have hapex : T.perm f i = i' := by rw [← hi, ← hi']; exact T.perm_apex f
  obtain ⟨⟨f', b⟩, hf'⟩ := T'.side.surjective (φ' u, i)
  obtain ⟨hpart', hperm'⟩ := h'.1 f'
  have hapex' := T'.perm_apex f'
  have hext : ∀ {σ τ : Equiv.Perm (Fin 4)} {a : Fin 4}, σ a = τ a →
      (∀ k, σ (a.succAbove k) = τ (a.succAbove k)) → σ = τ := fun {σ τ a} ha hk =>
    Equiv.ext fun c => by
      rcases eq_or_ne c a with rfl | hc
      · exact ha
      · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hc
        exact hk k
  cases b
  · rw [hf'] at hpart' hperm' hapex'
    simp only [Equiv.symm_apply_apply, hpart, Prod.ext_iff] at hpart'
    obtain ⟨e1, e2⟩ := hpart'
    have hσ : T'.perm f' = T.perm f := hext (a := i) (by rw [hapex', hapex, e2]) fun k => by
      rw [hperm', hperm, e2]
    refine Quot.sound ⟨f', ?_, ?_, ?_, ?_⟩
    · show φ' (φ.symm p.1) = _
      rw [hp, hu, hf']
    · show p.2.1 _ = 0
      rw [hf']; exact hx
    · show φ' (φ.symm q.1) = _
      rw [hq, hu', e1, Equiv.apply_symm_apply]
    · show q.2.1 = p.2.1 ∘ _
      rw [hy, hσ]
  · rw [hf'] at hpart' hperm' hapex'
    simp only [Equiv.symm_apply_apply] at hpart'
    have hp2 := (X.partner_involutive _).symm.trans (congrArg X.partner hpart')
    rw [hpart, Prod.ext_iff] at hp2
    obtain ⟨e1, e2⟩ := hp2
    simp only at e1 e2
    have hσ : T'.perm f' = (T.perm f).symm := hext (a := i')
      (by rw [← e2, hapex', Equiv.eq_symm_apply, e2, hapex])
      fun k => by
        conv_lhs => rw [← e2, hperm']
        rw [Equiv.eq_symm_apply, hperm]
    refine (Quot.sound ⟨f', ?_, ?_, ?_, ?_⟩).symm
    · show φ' (φ.symm q.1) = _
      rw [hq, hu', ← e1, Equiv.apply_symm_apply]
    · show q.2.1 _ = 0
      rw [hy, e2]
      show p.2.1 ((T.perm f).symm i') = 0
      rw [← hapex, Equiv.symm_apply_apply]
      exact hx
    · show φ' (φ.symm p.1) = _
      rw [hp, hu, hf']
    · show p.2.1 = q.2.1 ∘ _
      rw [hy, hσ]
      funext c
      simp

/-- The map of glued spaces between two triangulations by the same ordered triangulation. -/
def moveMap (h : X.IsTriangulationOf o T φ) (h' : X.IsTriangulationOf o' T' φ')
    (hI' : ∀ t a, T'.ideal (φ' t) a → T.ideal (φ t) a) :
    GluedSpace T.side T.perm T.ideal → GluedSpace T'.side T'.perm T'.ideal :=
  Quot.lift (movePoint φ φ' hI') fun _ _ => movePoint_eq_of_glueStep h h' hI'

/-- The map of glued spaces is continuous. -/
theorem continuous_moveMap (h : X.IsTriangulationOf o T φ) (h' : X.IsTriangulationOf o' T' φ')
    (hI' : ∀ t a, T'.ideal (φ' t) a → T.ideal (φ t) a) : Continuous (moveMap h h' hI') := by
  refine continuous_quot_lift _ (continuous_quot_mk.comp (continuous_sigma fun t => ?_))
  exact (continuous_sigmaMk (σ := fun t => truncatedTetrahedron (T'.ideal t))
    (i := φ' (φ.symm t))).comp (Continuous.subtype_mk
      (p := (· ∈ truncatedTetrahedron (T'.ideal (φ' (φ.symm t)))))
      (f := fun x : truncatedTetrahedron (T.ideal t) => (x : Fin 4 → ℝ)) continuous_subtype_val
      fun x => ⟨x.2.1, fun a ha => x.2.2 a (φ.apply_symm_apply t ▸ hI' _ a ha)⟩)

/-- Two triangulations by the same ordered triangulation, with the same vertices cut off, have
homeomorphic spaces, by the identity of each tetrahedron. -/
def triangulatedHomeomorph (h : X.IsTriangulationOf o T φ) (h' : X.IsTriangulationOf o' T' φ')
    (hI : ∀ t a, T.ideal (φ t) a ↔ T'.ideal (φ' t) a) :
    GluedSpace T.side T.perm T.ideal ≃ₜ GluedSpace T'.side T'.perm T'.ideal where
  toFun := moveMap h h' fun t a => (hI t a).2
  invFun := moveMap h' h fun t a => (hI t a).1
  left_inv := fun z => by
    induction z using Quot.ind with
    | mk p => exact congrArg (Quot.mk _) (Sigma.subtype_ext (by simp) rfl)
  right_inv := fun z => by
    induction z using Quot.ind with
    | mk p => exact congrArg (Quot.mk _) (Sigma.subtype_ext (by simp) rfl)
  continuous_toFun := continuous_moveMap h h' _
  continuous_invFun := continuous_moveMap h' h _

/-- **An ordered triangulation determines the space that it triangulates**, once the vertices cut
off are known: two subspaces of manifolds which it triangulates, with the same vertices cut off, are
homeomorphic, by a map which keeps the barycentric coordinates in every tetrahedron. -/
theorem exists_homeomorph_of_isTriangulationOf (h : X.IsTriangulationOf o T φ)
    (h' : X.IsTriangulationOf o' T' φ') (hI : ∀ t a, T.ideal (φ t) a ↔ T'.ideal (φ' t) a) :
    ∃ g : ↥S ≃ₜ ↥S', ∀ (t : X.Tet) (x : truncatedTetrahedron (T.ideal (φ t)))
      (x' : truncatedTetrahedron (T'.ideal (φ' t))), x.1 = x'.1 →
        g (T.homeo (Quot.mk _ ⟨φ t, x⟩)) = T'.homeo (Quot.mk _ ⟨φ' t, x'⟩) := by
  refine ⟨T.homeo.symm.trans ((triangulatedHomeomorph h h' hI).trans T'.homeo), fun t x x' hx =>
    congrArg T'.homeo ((congrArg (moveMap h h' fun t a => (hI t a).2)
      (T.homeo.symm_apply_apply _)).trans ?_)⟩
  exact congrArg (Quot.mk _) (Sigma.subtype_ext (by simp) hx)

/-- Two knots with a one-vertex H-triangulation by the same ordered triangulation and the same
edge have homeomorphic pairs: a homeomorphism of the manifolds takes the one to the other. -/
theorem exists_homeomorph_image_carrier
    {K : Knot.Link (𝓡 3) M 1} {K' : Knot.Link (𝓡 3) M' 1} {e : X.Edge}
    (h : X.IsOneVertexHTriangulation o K e) (h' : X.IsOneVertexHTriangulation o' K' e) :
    ∃ g : M ≃ₜ M', g '' K.carrier = K'.carrier := by
  obtain ⟨T, φ, hT, hI, -, hK⟩ := h
  obtain ⟨T', φ', hT', hI', -, hK'⟩ := h'
  obtain ⟨g₀, hg₀⟩ := exists_homeomorph_of_isTriangulationOf hT hT' fun t a =>
    iff_of_false (hI _ a) (hI' _ a)
  let g := (Homeomorph.Set.univ _).symm.trans (g₀.trans (Homeomorph.Set.univ _))
  have hg : ∀ t (x : truncatedTetrahedron (T.ideal (φ t))),
      g (T.homeo (Quot.mk _ ⟨φ t, x⟩)) = (T'.homeo (Quot.mk _
        ⟨φ' t, ⟨x.1, x.2.1, fun a ha => absurd ha (hI' _ a)⟩⟩) : M') := fun t x =>
    congrArg Subtype.val (hg₀ t x _ rfl)
  refine ⟨g, ?_⟩
  rw [← hK, ← hK']
  ext p
  constructor
  · rintro ⟨_, ⟨t, s, x, he, hsupp, rfl⟩, rfl⟩
    exact ⟨t, s, ⟨x.1, x.2.1, fun a ha => absurd ha (hI' _ a)⟩, he, hsupp, (hg t x).symm⟩
  · rintro ⟨t, s, x, he, hsupp, rfl⟩
    exact ⟨_, ⟨t, s, ⟨x.1, x.2.1, fun a ha => absurd ha (hI _ a)⟩, he, hsupp, rfl⟩,
      hg t ⟨x.1, x.2.1, fun a ha => absurd ha (hI _ a)⟩⟩

end QuantumTeichmuller.OrderedTriangulation

end
