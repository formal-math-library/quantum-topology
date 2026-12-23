import Canon.Lemmas.FurtherTheory.RelativeModular.StateSum.Gauge.Mates
import Canon.Lemmas.FurtherTheory.RelativeModular.StateSum.Renaming
import Canon.Lemmas.Links3.Proofs.StateSum.TetComplexGluing
import Canon.Lemmas.ThreeDIndex.Gluing
import Canon.Published3.Triangulation.OrientedIsomorphism

/-!
# Renamings of complexes of tetrahedra

A `SpineCalculus.TetComplex.Renaming` of complexes of tetrahedra with a link matches the tetrahedra,
faces, edges and vertices. Between the complexes of H-triangulations the renamings are the official
orientation-preserving combinatorial isomorphisms of the triangulations that match the edges of the
links.

## Main results

* `Published3.Links.Renamings.exists_renaming_iff`: the tetrahedra and vertices of the renamings.
* `Published3.Links.Renamings.renaming_unique`: they determine the renaming.
-/

open Function Published2.FacePairing SpineCalculus SpineCalculus.TetComplex TuraevViro
open scoped Manifold

noncomputable section

namespace Published3.Links.Renamings

open TetComplexes

variable {M M' : Type} [TopologicalSpace M] [TopologicalSpace M'] {K K' : TetComplex}

section Gluing

variable (h : complexSpace K ≃ₜ M)

theorem facePairing_false (f : K.Face) :
    (facePairing (triangulationOf K h)).partner (K.side (f, false)) = K.side (f, true) :=
  (triangulationOf K h).neighbourSide_side_false f

theorem facePairing_true (f : K.Face) :
    (facePairing (triangulationOf K h)).partner (K.side (f, true)) = K.side (f, false) :=
  (triangulationOf K h).neighbourSide_side_true f

theorem gluingMap_false (f : K.Face) :
    (facePairing (triangulationOf K h)).vertexMap (K.side (f, false)) = K.perm f :=
  (triangulationOf K h).gluingPerm_side_false f

theorem gluingMap_true (f : K.Face) :
    (facePairing (triangulationOf K h)).vertexMap (K.side (f, true)) = (K.perm f).symm :=
  (triangulationOf K h).gluingPerm_side_true f

variable {s : K.Tet × Fin 4} {a b : Fin 4}

/-- The gluing map sends the vertex opposite to a side to that opposite to its partner. -/
theorem gluingMap_self (s : K.Tet × Fin 4) :
    (facePairing (triangulationOf K h)).vertexMap s s.2 =
      ((facePairing (triangulationOf K h)).partner s).2 :=
  (triangulationOf K h).gluingPerm_apply_self s.1 s.2

/-- Glued vertices are equal, from either side of a face. -/
theorem vertex_gluingMap (ha : a ≠ s.2) : K.vertex ((facePairing (triangulationOf K h)).partner s).1
    ((facePairing (triangulationOf K h)).vertexMap s a) = K.vertex s.1 a := by
  obtain ⟨⟨f, _ | _⟩, rfl⟩ := K.side.surjective s
  · rw [facePairing_false, gluingMap_false]
    exact K.vertex_perm f a ha
  · rw [facePairing_true, gluingMap_true]
    refine (Eq.trans ?_ (K.vertex_perm f _ fun e => ha ?_)).symm
    · rw [Equiv.apply_symm_apply]
    · rw [← K.perm_apex, ← e, Equiv.apply_symm_apply]

/-- Glued edges are equal, from either side of a face. -/
theorem edge_gluingMap (hab : a ≠ b) (ha : a ≠ s.2) (hb : b ≠ s.2) :
    K.edge ((facePairing (triangulationOf K h)).partner s).1
      ((facePairing (triangulationOf K h)).vertexMap s a)
      ((facePairing (triangulationOf K h)).vertexMap s b) = K.edge s.1 a b := by
  obtain ⟨⟨f, _ | _⟩, rfl⟩ := K.side.surjective s
  · rw [facePairing_false, gluingMap_false]
    exact K.edge_perm f a b hab ha hb
  · rw [facePairing_true, gluingMap_true]
    have hne : ∀ c, c ≠ (K.side (f, true)).2 → (K.perm f).symm c ≠ (K.side (f, false)).2 :=
      fun c hc e => hc (by rw [← K.perm_apex, ← e, Equiv.apply_symm_apply])
    refine (Eq.trans ?_ (K.edge_perm f _ _ ((K.perm f).symm.injective.ne hab) (hne a ha)
      (hne b hb))).symm
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]

end Gluing

variable {h : complexSpace K ≃ₜ M} {h' : complexSpace K' ≃ₜ M'}

variable (h h') in
/-- A renaming matches glued sides. -/
theorem facePairing_relist (R : Renaming K K') (s : K.Tet × Fin 4) :
    (facePairing (triangulationOf K' h')).partner (R.tet s.1, R.relist s.1 s.2) =
      (R.tet ((facePairing (triangulationOf K h)).partner s).1,
        R.relist ((facePairing (triangulationOf K h)).partner s).1
          ((facePairing (triangulationOf K h)).partner s).2) := by
  have hf : K.faceOf (K.mate s).1 (K.mate s).2 = K.faceOf s.1 s.2 := K.faceOf_mate s
  refine ((K'.eq_or_eq_mate (x := (R.tet s.1, R.relist s.1 s.2))
    (y := (R.tet (K.mate s).1, R.relist (K.mate s).1 (K.mate s).2)) ?_).resolve_left ?_).symm
  · rw [R.faceOf_eq, R.faceOf_eq, hf]
  · intro e
    have e1 : (K.mate s).1 = s.1 := R.tet.injective (congrArg Prod.fst e)
    exact K.mate_fst_ne s e1

variable (h h') in
/-- A renaming is an isomorphism of the triangulations. -/
def toIso (R : Renaming K K') :
    TriangulationIso (triangulationOf K h) (triangulationOf K' h') where
  tet := R.tet
  vertex := R.relist
  ideal_iff _ _ := Iff.rfl
  facePairing_eq s := facePairing_relist h h' R s
  gluingMap_eq s := by
    have hs := facePairing_relist h h' R s
    refine gluing_unique K' (x := (R.tet s.1, R.relist s.1 s.2))
      (y := (facePairing (triangulationOf K' h')).partner (R.tet s.1, R.relist s.1 s.2)) ?_ ?_
      (fun b hb => vertex_gluingMap h' hb) fun b hb => ?_
    · exact (triangulationOf K' h').gluingPerm_apply_self _ _
    · rw [hs]
      simp [gluingMap_self]
    · obtain ⟨b, rfl⟩ := (R.relist s.1).surjective b
      rw [hs]
      simp only [Equiv.Perm.coe_mul, comp_apply, Equiv.Perm.inv_def, Equiv.symm_apply_apply]
      rw [R.vertex_eq, R.vertex_eq, vertex_gluingMap h fun e => hb (congrArg _ e)]

/-- An isomorphism matches the gluings of the first sides of the faces onto the second. -/
theorem facePairing_gluingMap_vertex
    (i : TriangulationIso (triangulationOf K h) (triangulationOf K' h')) (f : K.Face) (a : Fin 4) :
    ((facePairing (triangulationOf K' h')).partner (i.tet (K.side (f, false)).1,
        i.vertex (K.side (f, false)).1 (K.side (f, false)).2)).1 = i.tet (K.side (f, true)).1 ∧
      (facePairing (triangulationOf K' h')).vertexMap (i.tet (K.side (f, false)).1,
        i.vertex (K.side (f, false)).1 (K.side (f, false)).2) (i.vertex (K.side (f, false)).1 a) =
          i.vertex (K.side (f, true)).1 (K.perm f a) := by
  have h1 := i.facePairing_eq (K.side (f, false))
  have h2 := i.gluingMap_eq (K.side (f, false))
  rw [facePairing_false] at h1 h2
  rw [h1, h2, gluingMap_false]
  simp

/-- Two sides of a face go to two sides of a face. -/
theorem faceOf_eq_of_eq (i : TriangulationIso (triangulationOf K h) (triangulationOf K' h'))
    {t t' : K.Tet} {a a' : Fin 4} (e : K.faceOf t a = K.faceOf t' a') :
    K'.faceOf (i.tet t) (i.vertex t a) = K'.faceOf (i.tet t') (i.vertex t' a') := by
  obtain e1 | e1 := K.eq_or_eq_mate (x := (t', a')) (y := (t, a)) e
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e1
    rfl
  · have h1 := K'.faceOf_mate (i.tet t', i.vertex t' a')
    rw [show K'.mate (i.tet t', i.vertex t' a') = _ from i.facePairing_eq (t', a')] at h1
    rwa [show (facePairing (triangulationOf K h)).partner (t', a') = (t, a) from e1.symm] at h1

/-- Two surjections with the same fibres have the same values. -/
private theorem exists_equiv {X A B : Type*} {p : X → A} {q : X → B} (hp : Surjective p)
    (hq : Surjective q) (h : ∀ x y, p x = p y ↔ q x = q y) : ∃ E : A ≃ B, ∀ x, E (p x) = q x := by
  have hE : ∀ x, q (surjInv hp (p x)) = q x := fun x => (h _ _).1 (surjInv_eq hp _)
  refine ⟨Equiv.ofBijective (fun a => q (surjInv hp a)) ⟨fun a b e => ?_, fun b => ?_⟩, hE⟩
  · rw [← surjInv_eq hp a, ← surjInv_eq hp b, h]
    exact e
  · obtain ⟨x, rfl⟩ := hq b
    exact ⟨p x, hE x⟩

/-- The tetrahedra of `K` with the edges and the vertices of the corresponding ones of `K'`. -/
@[reducible] def pullback (i : TriangulationIso (triangulationOf K h) (triangulationOf K' h')) :
    TetComplex where
  Tet := K.Tet
  Face := K.Face
  Edge := K'.Edge
  Vertex := K'.Vertex
  side := K.side
  perm := K.perm
  perm_apex := K.perm_apex
  sign_perm := K.sign_perm
  vertex t a := K'.vertex (i.tet t) (i.vertex t a)
  vertex_injective t := (K'.vertex_injective _).comp (i.vertex t).injective
  vertex_perm f b hb := by
    have e := facePairing_gluingMap_vertex i f b
    rw [← e.1, ← e.2]
    exact vertex_gluingMap h' ((i.vertex _).injective.ne hb)
  edge t a b := K'.edge (i.tet t) (i.vertex t a) (i.vertex t b)
  edge_symm _ _ _ := K'.edge_symm _ _ _
  edge_perm f a b hab ha hb := by
    have e := facePairing_gluingMap_vertex i f
    rw [← (e a).1, ← (e a).2, ← (e b).2]
    exact edge_gluingMap h' ((i.vertex _).injective.ne hab) ((i.vertex _).injective.ne ha)
      ((i.vertex _).injective.ne hb)
  ends := K'.ends
  ends_edge t _ _ hab := K'.ends_edge _ _ _ ((i.vertex t).injective.ne hab)
  exists_edge_eq e := by
    obtain ⟨t, a, b, hab, rfl⟩ := K'.exists_edge_eq e
    obtain ⟨t, rfl⟩ := i.tet.surjective t
    obtain ⟨a, rfl⟩ := (i.vertex t).surjective a
    obtain ⟨b, rfl⟩ := (i.vertex t).surjective b
    exact ⟨t, a, b, fun h => hab (congrArg _ h), rfl⟩
  link := K'.link

section HTriangulation

variable [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) 1 M]
  {L : Set M} {o : Manifold.Orientation (𝓡 3) M}

/-- Equal vertices of a complex of an H-triangulation go to equal vertices. -/
theorem vertex_eq_of_eq (hK : IsHTriangulationBy L o K h)
    (i : TriangulationIso (triangulationOf K h) (triangulationOf K' h')) {t t' : K.Tet}
    {a a' : Fin 4} (e : K.vertex t a = K.vertex t' a') :
    K'.vertex (i.tet t) (i.vertex t a) = K'.vertex (i.tet t') (i.vertex t' a') :=
  vertex_eq_of_cornerPoint_eq (pullback i) h (hK.vertex_glued t a t' a' e)

/-- Equal edges of a complex of an H-triangulation go to equal edges. -/
theorem edge_eq_of_eq (hK : IsHTriangulationBy L o K h)
    (i : TriangulationIso (triangulationOf K h) (triangulationOf K' h')) {t t' : K.Tet}
    {a b a' b' : Fin 4} (hab : a ≠ b) (hab' : a' ≠ b') (e : K.edge t a b = K.edge t' a' b') :
    K'.edge (i.tet t) (i.vertex t a) (i.vertex t b) =
      K'.edge (i.tet t') (i.vertex t' a') (i.vertex t' b') :=
  edge_eq_of_edgeOf_eq (pullback i) h hab hab' (hK.edge_glued t a b t' a' b' hab hab' e)

variable [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M'] [IsManifold (𝓡 3) 1 M']
  {L' : Set M'} {o' : Manifold.Orientation (𝓡 3) M'}

/-- **Renamings.** Between the complexes of two H-triangulations, a bijection of the tetrahedra and
permutations of their vertices are those of a renaming exactly when they are those of an
orientation-preserving isomorphism of the triangulations and the edges of the links correspond. -/
theorem exists_renaming_iff (hK : IsHTriangulationBy L o K h)
    (hK' : IsHTriangulationBy L' o' K' h') (τ : K.Tet ≃ K'.Tet) (ρ : K.Tet → Equiv.Perm (Fin 4)) :
    (∃ R : Renaming K K', R.tet = τ ∧ R.relist = ρ) ↔
      (∃ i : TriangulationIso (triangulationOf K h) (triangulationOf K' h'),
        i.IsOrientationPreserving ∧ i.tet = τ ∧ i.vertex = ρ) ∧
        ∀ t a b, a ≠ b → (K'.edge (τ t) (ρ t a) (ρ t b) ∈ K'.link ↔ K.edge t a b ∈ K.link) := by
  constructor
  · rintro ⟨R, rfl, rfl⟩
    exact ⟨⟨toIso h h' R, R.sign_relist, rfl, rfl⟩, fun t a b hab => by
      rw [R.edge_eq t a b hab, R.mem_link]⟩
  · rintro ⟨⟨i, hs, rfl, rfl⟩, hl⟩
    obtain ⟨V, hV⟩ := exists_equiv (p := fun s : K.Tet × Fin 4 => K.vertex s.1 s.2)
      (q := fun s => K'.vertex (i.tet s.1) (i.vertex s.1 s.2))
      (fun v => by obtain ⟨t, a, rfl⟩ := hK.exists_vertex_eq v; exact ⟨(t, a), rfl⟩)
      (fun v => by
        obtain ⟨t, a, rfl⟩ := hK'.exists_vertex_eq v
        obtain ⟨t, rfl⟩ := i.tet.surjective t
        obtain ⟨a, rfl⟩ := (i.vertex t).surjective a
        exact ⟨(t, a), rfl⟩)
      fun s s' => ⟨vertex_eq_of_eq hK i, fun e => by
        simpa using vertex_eq_of_eq hK' i.symm e⟩
    obtain ⟨E, hE⟩ := exists_equiv
      (p := fun x : {x : K.Tet × Fin 4 × Fin 4 // x.2.1 ≠ x.2.2} => K.edge x.1.1 x.1.2.1 x.1.2.2)
      (q := fun x => K'.edge (i.tet x.1.1) (i.vertex x.1.1 x.1.2.1) (i.vertex x.1.1 x.1.2.2))
      (fun e => by obtain ⟨t, a, b, hab, rfl⟩ := K.exists_edge_eq e; exact ⟨⟨(t, a, b), hab⟩, rfl⟩)
      (fun e => by
        obtain ⟨t, a, b, hab, rfl⟩ := (pullback i).exists_edge_eq e
        exact ⟨⟨(t, a, b), hab⟩, rfl⟩)
      fun x x' => ⟨edge_eq_of_eq hK i x.2 x'.2, fun e => by
        simpa using edge_eq_of_eq hK' i.symm ((i.vertex _).injective.ne x.2)
          ((i.vertex _).injective.ne x'.2) e⟩
    obtain ⟨F, hF⟩ := exists_equiv (p := fun s : K.Tet × Fin 4 => K.faceOf s.1 s.2)
      (q := fun s => K'.faceOf (i.tet s.1) (i.vertex s.1 s.2))
      (fun f => by obtain ⟨t, a, rfl⟩ := K.exists_faceOf_eq f; exact ⟨(t, a), rfl⟩)
      (fun f => by
        obtain ⟨t, a, rfl⟩ := K'.exists_faceOf_eq f
        obtain ⟨t, rfl⟩ := i.tet.surjective t
        obtain ⟨a, rfl⟩ := (i.vertex t).surjective a
        exact ⟨(t, a), rfl⟩)
      fun s s' => ⟨faceOf_eq_of_eq i, fun e => by
        simpa using faceOf_eq_of_eq i.symm e⟩
    refine ⟨⟨i.tet, i.vertex, hs, F, E, V, fun t a => (hV (t, a)).symm,
      fun t a b hab => (hE ⟨(t, a, b), hab⟩).symm, fun t a => (hF (t, a)).symm, fun e => ?_⟩,
      rfl, rfl⟩
    obtain ⟨t, a, b, hab, rfl⟩ := K.exists_edge_eq e
    rw [← hl t a b hab]
    exact iff_of_eq (congrArg (· ∈ K'.link) (hE ⟨(t, a, b), hab⟩))

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M'] [IsManifold (𝓡 3) 1 M'] in
/-- A renaming of the complex of an H-triangulation is determined by the bijection of the tetrahedra
and the permutations of their vertices. -/
theorem renaming_unique (hK : IsHTriangulationBy L o K h) {R R' : Renaming K K'}
    (ht : R.tet = R'.tet) (hr : R.relist = R'.relist) : R = R' := by
  obtain ⟨τ, ρ, h1, F, E, V, h2, h3, h4, h5⟩ := R
  obtain ⟨τ', ρ', h1', F', E', V', h2', h3', h4', h5'⟩ := R'
  obtain rfl : τ = τ' := ht
  obtain rfl : ρ = ρ' := hr
  obtain rfl : F = F' := Equiv.ext fun f => by
    obtain ⟨t, a, rfl⟩ := K.exists_faceOf_eq f
    rw [← h4, h4']
  obtain rfl : E = E' := Equiv.ext fun e => by
    obtain ⟨t, a, b, hab, rfl⟩ := K.exists_edge_eq e
    rw [← h3 t a b hab, h3' t a b hab]
  obtain rfl : V = V' := Equiv.ext fun v => by
    obtain ⟨t, a, rfl⟩ := hK.exists_vertex_eq v
    rw [← h2, h2']
  rfl

end HTriangulation

end Published3.Links.Renamings

end
