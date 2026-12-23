/-
A homeomorphism of a triangulated surface that maps every face to itself is isotopic to the
identity.
-/
import Canon.Lemmas.Surface.IdealRealization.SimplyConnected
import Canon.Lemmas.Surface.PuncturedTriangulation
import Canon.Lemmas.Topology.Isotopy
import Canon.Lemmas.Topology.TriangleBoundaryIsotopy

/-!
# Homeomorphisms that preserve the faces of an ideal triangulation

Let `T` be an ideal triangulation of a space `S`.  A homeomorphism `h` of `S` which is given on
every face by a homeomorphism `psi f` of the ideal triangle (`h ∘ T.faceMap f = T.faceMap f ∘
psi f`), where `psi f` maps every side into itself and tends to every vertex at that vertex, is
isotopic to the identity.

On the closed triangle the extension of `psi f` is joined to the identity by an isotopy which on
the sides is the straight-line interpolation in barycentric coordinates
(`Homeomorph.exists_isotopy_stdSimplex_of_side`).  The gluing maps of the sides are affine, so
the isotopies of the faces agree on glued sides and descend to the surface.

## Main statements

* `Surface.FaceIsotopy.exists_isotopy_idealTriangle_of_side`: the isotopy of one ideal triangle.
* `Surface.IdealRealization.faceHomeomorph`: the homeomorphism of a glued space of triangles
  induced by homeomorphisms of the triangles that respect the gluing.
* `Surface.IdealTriangulation.isotopicB_refl_of_faceMap_comm`: the isotopy of the surface.
-/

open Set Filter Topology unitInterval

namespace Surface

namespace FaceIsotopy

/-- The extension of a self-map of the ideal triangle to the closed triangle which fixes the
three corners. -/
noncomputable def extend (g : idealTriangle → idealTriangle) (x : stdSimplex ℝ (Fin 3)) :
    stdSimplex ℝ (Fin 3) :=
  open Classical in if h : ∃ i, (x : Fin 3 → ℝ) i = 1 then x else toSimplex (g (ofSimplex x h))

/-- The extension on the points of the ideal triangle. -/
theorem extend_toSimplex (g : idealTriangle → idealTriangle) (x : idealTriangle) :
    extend g (toSimplex x) = toSimplex (g x) := by
  unfold extend
  rw [dif_neg (not_exists_toSimplex_eq_one x)]
  rfl

/-- The extension fixes the corners. -/
theorem extend_of_exists (g : idealTriangle → idealTriangle) {x : stdSimplex ℝ (Fin 3)}
    (h : ∃ i, (x : Fin 3 → ℝ) i = 1) : extend g x = x :=
  dif_pos h

/-- The extension off the corners. -/
theorem extend_of_not_exists (g : idealTriangle → idealTriangle) {x : stdSimplex ℝ (Fin 3)}
    (h : ¬ ∃ i, (x : Fin 3 → ℝ) i = 1) : extend g x = toSimplex (g (ofSimplex x h)) :=
  dif_neg h

/-- The extensions of two maps inverse to each other are inverse to each other. -/
theorem extend_extend {g g' : idealTriangle → idealTriangle} (hgg : ∀ x, g (g' x) = x)
    (x : stdSimplex ℝ (Fin 3)) : extend g (extend g' x) = x := by
  by_cases h : ∃ i, (x : Fin 3 → ℝ) i = 1
  · rw [extend_of_exists g' h, extend_of_exists g h]
  · rw [extend_of_not_exists g' h, extend_toSimplex, hgg]
    rfl

/-- The extension to the closed triangle of a continuous self-map of the ideal triangle which
tends to every vertex at that vertex is continuous. -/
theorem continuous_extend {g : idealTriangle → idealTriangle} (hg : Continuous g)
    (hvert : ∀ j : Fin 3, Tendsto (fun x => ((g x : idealTriangle) : Fin 3 → ℝ) j)
      (comap (fun z : idealTriangle => (z : Fin 3 → ℝ) j) (𝓝 1)) (𝓝 1)) :
    Continuous (extend g) := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases h : ∃ i, (x : Fin 3 → ℝ) i = 1
  · obtain ⟨j, hj⟩ := h
    -- the coordinate `j` of the extension tends to `1` at the corner `j`
    have key : Tendsto (fun y : stdSimplex ℝ (Fin 3) => (extend g y : Fin 3 → ℝ) j) (𝓝 x)
        (𝓝 1) := by
      intro W hW
      obtain ⟨V, hV, hVW⟩ := hvert j hW
      have hcont : Continuous fun y : stdSimplex ℝ (Fin 3) => (y : Fin 3 → ℝ) j :=
        (continuous_apply j).comp continuous_subtype_val
      have hmem : (fun y : stdSimplex ℝ (Fin 3) => (y : Fin 3 → ℝ) j) ⁻¹' (V ∩ W) ∈ 𝓝 x :=
        hcont.continuousAt.preimage_mem_nhds (by rw [hj]; exact inter_mem hV hW)
      rw [Filter.mem_map]
      refine mem_of_superset hmem fun y hy => ?_
      by_cases hy1 : ∃ i, (y : Fin 3 → ℝ) i = 1
      · rw [mem_preimage, extend_of_exists g hy1]
        exact hy.2
      · rw [mem_preimage, extend_of_not_exists g hy1]
        exact hVW (show ofSimplex y hy1 ∈ _ from hy.1)
    rw [ContinuousAt, extend_of_exists g ⟨j, hj⟩, tendsto_subtype_rng, tendsto_pi_nhds]
    intro i
    change Tendsto (fun y : stdSimplex ℝ (Fin 3) => (extend g y : Fin 3 → ℝ) i) (𝓝 x)
      (𝓝 ((x : Fin 3 → ℝ) i))
    by_cases hij : i = j
    · subst hij
      rw [hj]
      exact key
    · have hxi : (x : Fin 3 → ℝ) i = 0 := by
        rw [eq_triangleCorner hj, triangleCorner_apply, if_neg hij]
      rw [hxi]
      have hup : Tendsto (fun y : stdSimplex ℝ (Fin 3) => 1 - (extend g y : Fin 3 → ℝ) j) (𝓝 x)
          (𝓝 0) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub key
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup
        (fun y => (extend g y).2.1 i) fun y => ?_
      obtain ⟨h0, h1, h2, hs⟩ := stdSimplex_coords (extend g y)
      change (extend g y : Fin 3 → ℝ) i ≤ 1 - (extend g y : Fin 3 → ℝ) j
      fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> linarith
  · have hx : x = toSimplex (ofSimplex x h) := rfl
    rw [hx, ← isOpenEmbedding_toSimplex.continuousAt_iff]
    have hcomp : extend g ∘ toSimplex = toSimplex ∘ g := funext (extend_toSimplex g)
    rw [hcomp]
    exact (continuous_toSimplex.comp hg).continuousAt

/-- The extension to the closed triangle of a homeomorphism of the ideal triangle which tends to
every vertex at that vertex, as a homeomorphism. -/
noncomputable def extendHomeomorph (psi : idealTriangle ≃ₜ idealTriangle)
    (hvert : ∀ j : Fin 3, Tendsto (fun x => ((psi x : idealTriangle) : Fin 3 → ℝ) j)
      (comap (fun z : idealTriangle => (z : Fin 3 → ℝ) j) (𝓝 1)) (𝓝 1)) :
    stdSimplex ℝ (Fin 3) ≃ₜ stdSimplex ℝ (Fin 3) :=
  Continuous.homeoOfEquivCompactToT2
    (f := ⟨extend psi, extend psi.symm, extend_extend psi.symm_apply_apply,
      extend_extend psi.apply_symm_apply⟩) (continuous_extend psi.continuous hvert)

/-- A homeomorphism of the closed triangle that fixes the corners restricts to a homeomorphism of
the ideal triangle. -/
theorem exists_homeomorph_toSimplex (e : stdSimplex ℝ (Fin 3) ≃ₜ stdSimplex ℝ (Fin 3))
    (hfix : ∀ x : stdSimplex ℝ (Fin 3), (∃ i, (x : Fin 3 → ℝ) i = 1) → e x = x) :
    ∃ e' : idealTriangle ≃ₜ idealTriangle, ∀ x, toSimplex (e' x) = e (toSimplex x) := by
  have hmem : ∀ e : stdSimplex ℝ (Fin 3) ≃ₜ stdSimplex ℝ (Fin 3),
      (∀ x : stdSimplex ℝ (Fin 3), (∃ i, (x : Fin 3 → ℝ) i = 1) → e x = x) →
      ∀ x : idealTriangle, ¬ ∃ i, (e (toSimplex x) : Fin 3 → ℝ) i = 1 := by
    intro e he x h
    have h2 := e.injective (he _ h)
    rw [h2] at h
    exact not_exists_toSimplex_eq_one x h
  have hfix' : ∀ x : stdSimplex ℝ (Fin 3), (∃ i, (x : Fin 3 → ℝ) i = 1) → e.symm x = x :=
    fun x hx => by rw [Homeomorph.symm_apply_eq, hfix x hx]
  refine ⟨{ toFun := fun x => ofSimplex (e (toSimplex x)) (hmem e hfix x)
            invFun := fun x => ofSimplex (e.symm (toSimplex x)) (hmem e.symm hfix' x)
            left_inv := fun x => ?_
            right_inv := fun x => ?_
            continuous_toFun := ?_
            continuous_invFun := ?_ }, fun x => rfl⟩
  · apply Subtype.ext
    change (e.symm (e (toSimplex x)) : Fin 3 → ℝ) = x
    rw [e.symm_apply_apply]
    rfl
  · apply Subtype.ext
    change (e (e.symm (toSimplex x)) : Fin 3 → ℝ) = x
    rw [e.apply_symm_apply]
    rfl
  · refine isOpenEmbedding_toSimplex.isInducing.continuous_iff.2 ?_
    exact e.continuous.comp continuous_toSimplex
  · refine isOpenEmbedding_toSimplex.isInducing.continuous_iff.2 ?_
    exact e.symm.continuous.comp continuous_toSimplex

/-- **Isotopy of the ideal triangle with straight boundary values.**  A homeomorphism `psi` of
the ideal triangle that maps every side into itself and tends to every vertex at that vertex is
joined to the identity by a continuous family `G` of homeomorphisms of the ideal triangle which
are given on the sides by the straight-line interpolation `x ↦ (1 - s) x + s psi x`; a point is
on a side exactly when its image under a stage is. -/
theorem exists_isotopy_idealTriangle_of_side (psi : idealTriangle ≃ₜ idealTriangle)
    (hside : ∀ (k : Fin 3) (x : idealTriangle), (x : Fin 3 → ℝ) k = 0 →
      ((psi x : idealTriangle) : Fin 3 → ℝ) k = 0)
    (hvert : ∀ j : Fin 3, Tendsto (fun x => ((psi x : idealTriangle) : Fin 3 → ℝ) j)
      (comap (fun z : idealTriangle => (z : Fin 3 → ℝ) j) (𝓝 1)) (𝓝 1)) :
    ∃ G : C(I × idealTriangle, idealTriangle),
      (∀ x, G (0, x) = x) ∧ (∀ x, G (1, x) = psi x) ∧ (∀ s, IsHomeomorph fun x => G (s, x)) ∧
      (∀ (s : I) (k : Fin 3) (x : idealTriangle), (x : Fin 3 → ℝ) k = 0 →
        ((G (s, x) : idealTriangle) : Fin 3 → ℝ) =
          (1 - (s : ℝ)) • (x : Fin 3 → ℝ) + (s : ℝ) • ((psi x : idealTriangle) : Fin 3 → ℝ)) ∧
      ∀ (s : I) (k : Fin 3) (x : idealTriangle),
        ((G (s, x) : idealTriangle) : Fin 3 → ℝ) k = 0 → (x : Fin 3 → ℝ) k = 0 := by
  have hψ : ∀ x : stdSimplex ℝ (Fin 3), extendHomeomorph psi hvert x = extend psi x := fun x => rfl
  have hψside : ∀ (i : Fin 3) (x : stdSimplex ℝ (Fin 3)), x.1 i = 0 →
      (extendHomeomorph psi hvert x).1 i = 0 := by
    intro i x hx
    rw [hψ]
    by_cases h : ∃ i, (x : Fin 3 → ℝ) i = 1
    · rw [extend_of_exists psi h]
      exact hx
    · rw [extend_of_not_exists psi h]
      exact hside i (ofSimplex x h) hx
  obtain ⟨G, hG0, hG1, hGhom, hGform, hGzero⟩ :=
    Homeomorph.exists_isotopy_stdSimplex_of_side (extendHomeomorph psi hvert) hψside
  -- the stages fix the corners
  have hfix : ∀ (s : I) (x : stdSimplex ℝ (Fin 3)), (∃ i, (x : Fin 3 → ℝ) i = 1) →
      G (s, x) = x := by
    rintro s x ⟨j, hj⟩
    have h0 : ∃ i, x.1 i = 0 := by
      refine ⟨j + 1, ?_⟩
      have hne : j + 1 ≠ j := by fin_cases j <;> decide
      change (x : Fin 3 → ℝ) (j + 1) = 0
      rw [eq_triangleCorner hj, triangleCorner_apply, if_neg hne]
    apply Subtype.ext
    rw [hGform s x h0, hψ, extend_of_exists psi ⟨j, hj⟩, ← add_smul]
    simp
  -- the stages, restricted to the ideal triangle
  choose e he using fun s : I => exists_homeomorph_toSimplex ((hGhom s).homeomorph) (hfix s)
  have he' : ∀ (s : I) (x : idealTriangle), toSimplex (e s x) = G (s, toSimplex x) := he
  have hcont : Continuous fun p : I × idealTriangle => e p.1 p.2 := by
    refine isOpenEmbedding_toSimplex.isInducing.continuous_iff.2 ?_
    have h : (toSimplex ∘ fun p : I × idealTriangle => e p.1 p.2) =
        fun p => G (p.1, toSimplex p.2) := funext fun p => he' p.1 p.2
    rw [h]
    exact G.continuous.comp (continuous_fst.prodMk (continuous_toSimplex.comp continuous_snd))
  have hval : ∀ (s : I) (x : idealTriangle),
      ((e s x : idealTriangle) : Fin 3 → ℝ) = (G (s, toSimplex x)).1 := fun s x =>
    congrArg Subtype.val (he' s x)
  refine ⟨⟨fun p => e p.1 p.2, hcont⟩, fun x => ?_, fun x => ?_, fun s => (e s).isHomeomorph,
    fun s k x hx => ?_, fun s k x hx => ?_⟩
  · apply Subtype.ext
    change ((e 0 x : idealTriangle) : Fin 3 → ℝ) = x
    rw [hval, hG0]
    rfl
  · apply Subtype.ext
    change ((e 1 x : idealTriangle) : Fin 3 → ℝ) = psi x
    rw [hval, hG1, hψ, extend_toSimplex]
    rfl
  · change ((e s x : idealTriangle) : Fin 3 → ℝ) = _
    rw [hval, hGform s (toSimplex x) ⟨k, hx⟩, hψ, extend_toSimplex]
    rfl
  · change ((e s x : idealTriangle) : Fin 3 → ℝ) k = 0 at hx
    rw [hval] at hx
    exact hGzero s k (toSimplex x) hx

end FaceIsotopy

namespace IdealRealization

variable {F E : Type*} {side : F → Fin 3 → E}

/-- A continuous family of maps on the triangles that agree on glued points induces a continuous
family of maps on the glued space. -/
theorem continuous_lift_prod {Y Z : Type*} [TopologicalSpace Y] [LocallyCompactSpace Y]
    [TopologicalSpace Z] {Φ : Y → F → idealTriangle → Z}
    (h : ∀ (y : Y) (p q : (_ : F) × idealTriangle), SideGlued side p q →
      Φ y p.1 p.2 = Φ y q.1 q.2)
    (hΦ : ∀ f, Continuous fun p : Y × idealTriangle => Φ p.1 f p.2) :
    Continuous fun p : Y × IdealRealization side => lift (Φ p.1) (h p.1) p.2 := by
  refine (isQuotientMap_mk (side := side)).continuous_lift_prod_right ?_
  have key : Continuous fun q : (_ : F) × (idealTriangle × Y) => Φ q.2.2 q.1 q.2.1 :=
    continuous_sigma fun f => (hΦ f).comp continuous_swap
  exact key.comp ((Homeomorph.sigmaProdDistrib (X := fun _ : F => idealTriangle)
    (Y := Y)).continuous.comp continuous_swap)

/-- If homeomorphisms of the triangles respect the gluing and a point is on a side as soon as
its image is, then their inverses respect the gluing. -/
theorem sideGlued_symm_apply (hs : SideLeTwo side) (e : F → idealTriangle ≃ idealTriangle)
    (hzero : ∀ (f : F) (k : Fin 3) (x : idealTriangle),
      ((e f x : idealTriangle) : Fin 3 → ℝ) k = 0 → (x : Fin 3 → ℝ) k = 0)
    (he : ∀ p q : (_ : F) × idealTriangle, SideGlued side p q →
      SideGlued side ⟨p.1, e p.1 p.2⟩ ⟨q.1, e q.1 q.2⟩)
    {p q : (_ : F) × idealTriangle} (hpq : SideGlued side p q) :
    SideGlued side ⟨p.1, (e p.1).symm p.2⟩ ⟨q.1, (e q.1).symm q.2⟩ := by
  obtain ⟨f, x⟩ := p
  obtain ⟨g, y⟩ := q
  obtain ⟨k, l, hne, hl, hx, hy, h1, h2⟩ := hpq
  have hx' : (((e f).symm x : idealTriangle) : Fin 3 → ℝ) (k + 2) = 0 :=
    hzero f (k + 2) _ (by rw [Equiv.apply_symm_apply]; exact hx)
  have hg := sideGlued_sideSwap hne hl hx'
  have hg' := he _ _ hg
  simp only [Equiv.apply_symm_apply] at hg'
  have hxy : SideGlued side ⟨g, y⟩ ⟨f, x⟩ := SideGlued.symm ⟨k, l, hne, hl, hx, hy, h1, h2⟩
  have heq := hxy.eq_of_glued hs hg'
  rw [Sigma.mk.injEq] at heq
  have hy' : y = e g (IdealTriangulation.sideSwap l k ((e f).symm x)) := eq_of_heq heq.2
  have hy'' : (e g).symm y = IdealTriangulation.sideSwap l k ((e f).symm x) := by
    rw [hy', Equiv.symm_apply_apply]
  change SideGlued side ⟨f, (e f).symm x⟩ ⟨g, (e g).symm y⟩
  rw [hy'']
  exact hg

/-- The homeomorphism of the glued space induced by homeomorphisms of the triangles which, with
their inverses, respect the gluing. -/
def faceHomeomorph (e : F → idealTriangle ≃ₜ idealTriangle)
    (he : ∀ p q : (_ : F) × idealTriangle, SideGlued side p q →
      SideGlued side ⟨p.1, e p.1 p.2⟩ ⟨q.1, e q.1 q.2⟩)
    (he' : ∀ p q : (_ : F) × idealTriangle, SideGlued side p q →
      SideGlued side ⟨p.1, (e p.1).symm p.2⟩ ⟨q.1, (e q.1).symm q.2⟩) :
    IdealRealization side ≃ₜ IdealRealization side where
  toFun := lift (fun f x => mk side f (e f x)) fun p q h => mk_eq_mk_of_glued (he p q h)
  invFun := lift (fun f x => mk side f ((e f).symm x)) fun p q h => mk_eq_mk_of_glued (he' p q h)
  left_inv z := by
    obtain ⟨f, x, rfl⟩ := exists_rep z
    rw [lift_mk, lift_mk, Homeomorph.symm_apply_apply]
  right_inv z := by
    obtain ⟨f, x, rfl⟩ := exists_rep z
    rw [lift_mk, lift_mk, Homeomorph.apply_symm_apply]
  continuous_toFun := continuous_lift _ fun f => (continuous_mk side f).comp (e f).continuous
  continuous_invFun :=
    continuous_lift _ fun f => (continuous_mk side f).comp (e f).symm.continuous

/-- The induced homeomorphism of the glued space on the point of a triangle. -/
@[simp]
theorem faceHomeomorph_mk (e : F → idealTriangle ≃ₜ idealTriangle)
    (he : ∀ p q : (_ : F) × idealTriangle, SideGlued side p q →
      SideGlued side ⟨p.1, e p.1 p.2⟩ ⟨q.1, e q.1 q.2⟩)
    (he' : ∀ p q : (_ : F) × idealTriangle, SideGlued side p q →
      SideGlued side ⟨p.1, (e p.1).symm p.2⟩ ⟨q.1, (e q.1).symm q.2⟩) (f : F)
    (x : idealTriangle) : faceHomeomorph e he he' (mk side f x) = mk side f (e f x) :=
  rfl

end IdealRealization

namespace IdealTriangulation

variable {F E S : Type*} [TopologicalSpace S] (T : IdealTriangulation S F E)

/-- Self-maps of the triangles which cover a self-map of the surface and map every side into
itself are compatible with the gluing of the sides. -/
theorem apply_eq_of_faceMap_comm {h : S → S} {psi : F → idealTriangle → idealTriangle}
    (hpsi : ∀ f, Function.Injective (psi f))
    (hcomm : ∀ f x, h (T.faceMap f x) = T.faceMap f (psi f x))
    (hside : ∀ (f : F) (k : Fin 3) (x : idealTriangle), (x : Fin 3 → ℝ) k = 0 →
      ((psi f x : idealTriangle) : Fin 3 → ℝ) k = 0)
    {f g : F} {k l : Fin 3} {x y : idealTriangle} (hne : (f, k) ≠ (g, l))
    (hs : T.side f k = T.side g l) (hx : (x : Fin 3 → ℝ) (k + 2) = 0)
    (hy : (y : Fin 3 → ℝ) (l + 2) = 0) (h1 : (y : Fin 3 → ℝ) l = (x : Fin 3 → ℝ) (k + 1))
    (h2 : (y : Fin 3 → ℝ) (l + 1) = (x : Fin 3 → ℝ) k) :
    ((psi g y : idealTriangle) : Fin 3 → ℝ) l = ((psi f x : idealTriangle) : Fin 3 → ℝ) (k + 1) ∧
      ((psi g y : idealTriangle) : Fin 3 → ℝ) (l + 1) =
        ((psi f x : idealTriangle) : Fin 3 → ℝ) k := by
  have hglue : T.faceMap f x = T.faceMap g y :=
    T.faceMap_eq_faceMap_iff.2 (Or.inr ⟨k, l, hne, hs, hx, hy, h1, h2⟩)
  have hglue' : T.faceMap f (psi f x) = T.faceMap g (psi g y) := by
    rw [← hcomm, ← hcomm, hglue]
  rcases T.faceMap_eq_faceMap_iff.1 hglue' with ⟨rfl, hxy⟩ | ⟨k', l', -, -, hx', hy', h1', h2'⟩
  · have hxy' := hpsi f hxy
    subst hxy'
    have hkl : k = l := side_unique x.2 hx hy
    exact absurd (by rw [hkl]) hne
  · have hk : k' = k := side_unique (psi f x).2 hx' (hside f (k + 2) x hx)
    have hl : l' = l := side_unique (psi g y).2 hy' (hside g (l + 2) y hy)
    subst hk hl
    exact ⟨h1', h2'⟩

/-- **A homeomorphism that preserves the faces is isotopic to the identity.**  Let `h` be a
homeomorphism of a surface with an ideal triangulation `T` which is given on every face `f` by a
homeomorphism `psi f` of the ideal triangle, where `psi f` maps every side of the triangle into
itself and tends to every vertex at that vertex.  Then `h` is isotopic to the identity. -/
theorem isotopicB_refl_of_faceMap_comm (h : S ≃ₜ S) (psi : F → idealTriangle ≃ₜ idealTriangle)
    (hcomm : ∀ f x, h (T.faceMap f x) = T.faceMap f (psi f x))
    (hside : ∀ (f : F) (k : Fin 3) (x : idealTriangle), (x : Fin 3 → ℝ) k = 0 →
      ((psi f x : idealTriangle) : Fin 3 → ℝ) k = 0)
    (hvert : ∀ (f : F) (j : Fin 3), Tendsto (fun x => ((psi f x : idealTriangle) : Fin 3 → ℝ) j)
      (comap (fun z : idealTriangle => (z : Fin 3 → ℝ) j) (𝓝 1)) (𝓝 1)) :
    (Homeomorph.refl S).IsotopicB h := by
  choose G hG0 hG1 hGhom hGform hGzero using fun f =>
    FaceIsotopy.exists_isotopy_idealTriangle_of_side (psi f) (hside f) (hvert f)
  -- the stages respect the gluing
  have hglue : ∀ (s : I) (p q : (_ : F) × idealTriangle), SideGlued T.side p q →
      SideGlued T.side ⟨p.1, G p.1 (s, p.2)⟩ ⟨q.1, G q.1 (s, q.2)⟩ := by
    rintro s ⟨f, x⟩ ⟨g, y⟩ ⟨k, l, hne, hs, hx, hy, h1, h2⟩
    obtain ⟨e1, e2⟩ := T.apply_eq_of_faceMap_comm (fun f => (psi f).injective) hcomm hside hne hs
      hx hy h1 h2
    have hx' : (x : Fin 3 → ℝ) (k + 2) = 0 := hx
    have hy' : (y : Fin 3 → ℝ) (l + 2) = 0 := hy
    have h1' : (y : Fin 3 → ℝ) l = (x : Fin 3 → ℝ) (k + 1) := h1
    have h2' : (y : Fin 3 → ℝ) (l + 1) = (x : Fin 3 → ℝ) k := h2
    refine ⟨k, l, hne, hs, ?_, ?_, ?_, ?_⟩
    · change ((G f (s, x) : idealTriangle) : Fin 3 → ℝ) (k + 2) = 0
      rw [hGform f s (k + 2) x hx']
      simp [hx', hside f (k + 2) x hx']
    · change ((G g (s, y) : idealTriangle) : Fin 3 → ℝ) (l + 2) = 0
      rw [hGform g s (l + 2) y hy']
      simp [hy', hside g (l + 2) y hy']
    · change ((G g (s, y) : idealTriangle) : Fin 3 → ℝ) l =
        ((G f (s, x) : idealTriangle) : Fin 3 → ℝ) (k + 1)
      rw [hGform g s (l + 2) y hy', hGform f s (k + 2) x hx']
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [h1', e1]
    · change ((G g (s, y) : idealTriangle) : Fin 3 → ℝ) (l + 1) =
        ((G f (s, x) : idealTriangle) : Fin 3 → ℝ) k
      rw [hGform g s (l + 2) y hy', hGform f s (k + 2) x hx']
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [h2', e2]
  -- the stages as homeomorphisms of the triangles, and their inverses
  let e : I → F → idealTriangle ≃ₜ idealTriangle := fun s f => (hGhom f s).homeomorph
  have hglue' : ∀ (s : I) (p q : (_ : F) × idealTriangle), SideGlued T.side p q →
      SideGlued T.side ⟨p.1, (e s p.1).symm p.2⟩ ⟨q.1, (e s q.1).symm q.2⟩ := fun s p q hpq =>
    IdealRealization.sideGlued_symm_apply T.sideLeTwo (fun f => (e s f).toEquiv)
      (fun f k x hx => hGzero f s k x hx) (hglue s) hpq
  -- the stages on the glued space
  let R : I → IdealRealization T.side ≃ₜ IdealRealization T.side := fun s =>
    IdealRealization.faceHomeomorph (e s) (hglue s) (hglue' s)
  have hR : ∀ (s : I) (f : F) (x : idealTriangle),
      R s (IdealRealization.mk T.side f x) = IdealRealization.mk T.side f (G f (s, x)) :=
    fun s f x => IdealRealization.faceHomeomorph_mk (e s) (hglue s) (hglue' s) f x
  have hcont : Continuous fun p : I × IdealRealization T.side => R p.1 p.2 :=
    IdealRealization.continuous_lift_prod
      (Φ := fun (s : I) (f : F) (x : idealTriangle) => IdealRealization.mk T.side f (G f (s, x)))
      (fun s p q hpq => IdealRealization.mk_eq_mk_of_glued (hglue s p q hpq))
      fun f => (IdealRealization.continuous_mk T.side f).comp (G f).continuous
  refine Homeomorph.isotopic_iff.2 ⟨⟨fun p => T.toHomeomorph (R p.1 (T.toHomeomorph.symm p.2)),
    T.toHomeomorph.continuous.comp (hcont.comp (continuous_fst.prodMk
      (T.toHomeomorph.symm.continuous.comp continuous_snd)))⟩, fun z => ?_, fun z => ?_,
    fun s => (T.toHomeomorph.symm.trans ((R s).trans T.toHomeomorph)).isHomeomorph⟩
  · obtain ⟨f, x, rfl⟩ := T.exists_faceMap_eq z
    change T.toHomeomorph (R 0 (T.toHomeomorph.symm (T.toHomeomorph
      (IdealRealization.mk T.side f x)))) = T.toHomeomorph (IdealRealization.mk T.side f x)
    rw [T.toHomeomorph.symm_apply_apply, hR, hG0]
  · obtain ⟨f, x, rfl⟩ := T.exists_faceMap_eq z
    change T.toHomeomorph (R 1 (T.toHomeomorph.symm (T.toHomeomorph
      (IdealRealization.mk T.side f x)))) = h (T.faceMap f x)
    rw [T.toHomeomorph.symm_apply_apply, hR, hG1, hcomm]
    rfl

end IdealTriangulation

end Surface
