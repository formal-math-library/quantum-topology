import Canon.Lemmas.HandleCalculus.Collapse.Adapted
import Canon.Lemmas.PiecewiseLinear.Elimination
import Canon.Lemmas.PiecewiseLinear.SignFlags
import Canon.Lemmas.SimplicialComplex.LinearImage
import Canon.Topology.PiecewiseLinear.LocallyFinite

/-!
# Piecewise linear maps are simplicial on subdivisions

Let `f` be a map between the polyhedra of finite complexes that is linear on the simplices of a
subdivision of the first.  Then both complexes have subdivisions between which `f` is simplicial:
it takes the vertices of a simplex to those of a simplex and is affine on the simplex.

The subdivisions are derived from the cells into which finitely many hyperplanes cut the polyhedra.
The hyperplanes in the target are chosen so that the cells in the graph of `f` lie over whole cells.

## Main results

* `Geometry.SimplicialComplex.isPiecewiseLinear_iff_exists_subdivisions`
-/

open PiecewiseLinear Set SignType

namespace Geometry.SimplicialComplex

/-- Finitely many affine functionals for which finitely many simplices are closed unions of
cells. -/
theorem exists_functionals_cells {P : Type*} [AddCommGroup P] [Module ℝ P] [FiniteDimensional ℝ P]
    {U : Set (Finset P)} (hU : U.Finite) (hind : ∀ u ∈ U, AffineIndependent ℝ ((↑) : u → P)) :
    ∃ Λ : Finset (P →ᵃ[ℝ] ℝ), ∀ u ∈ U, ∀ y ∈ convexHull ℝ (u : Set P), ∀ x, SignLE Λ x y →
      x ∈ convexHull ℝ (u : Set P) := by
  obtain ⟨F, hF, h⟩ := HandleCalculus.exists_functionals_cut ⊤ U (fun _ _ _ _ => trivial) hind
  refine ⟨(hU.biUnion hF).toFinset, fun u hu y hy x hxy => (h u hu x trivial).2 fun ℓ hℓ => ?_⟩
  by_contra! hx
  exact ((h u hu y trivial).1 hy ℓ hℓ).not_gt
    ((hxy ℓ ((hU.biUnion hF).mem_toFinset.2 (mem_biUnion hu hℓ))).2 hx)

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W]

/-- A compact set contains no ray. -/
theorem exists_notMem_of_isCompact {X : Set V} (hX : IsCompact X) (x : V) {u : V} (hu : u ≠ 0) :
    ∃ t : ℝ, 0 ≤ t ∧ x + t • u ∉ X := by
  obtain ⟨R, hR⟩ := hX.isBounded.exists_norm_le
  have hu' : 0 < ‖u‖ := norm_pos_iff.2 hu
  refine ⟨(|R| + ‖x‖ + 1) / ‖u‖, by positivity, fun h => ?_⟩
  have h1 := hR _ h
  have h2 : ‖((|R| + ‖x‖ + 1) / ‖u‖) • u‖ = |R| + ‖x‖ + 1 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hu'.ne']
  have h3 := norm_sub_le (x + ((|R| + ‖x‖ + 1) / ‖u‖) • u) x
  rw [add_sub_cancel_left, h2] at h3
  linarith [le_abs_self R]

/-- **Derived complexes.**  Let finitely many simplices be closed unions of cells, and let every
cell in them have a point in `A`.  Then their union is the polyhedron of a finite complex, each
simplex of which lies in one of them.  Its vertices are points of `A`, one in each cell, and its
simplices are the chains of vertices. -/
theorem exists_derived_complex {Λ : Finset (V →ᵃ[ℝ] ℝ)} {U : Set (Finset V)} (hU : U.Finite)
    (hΛ : ∀ u ∈ U, ∀ y ∈ convexHull ℝ (u : Set V), ∀ x, SignLE Λ x y →
      x ∈ convexHull ℝ (u : Set V)) {A : Set V}
    (hA : ∀ u ∈ U, ∀ x ∈ convexHull ℝ (u : Set V), ∃ z ∈ A, ∀ ℓ ∈ Λ, sign (ℓ z) = sign (ℓ x)) :
    ∃ K : SimplicialComplex ℝ V, K.faces.Finite ∧ K.space = ⋃ u ∈ U, convexHull ℝ (u : Set V) ∧
      K.vertices ⊆ A ∧ (∀ s ∈ K.faces, ∃ u ∈ U, (s : Set V) ⊆ convexHull ℝ (u : Set V)) ∧
      (∀ x ∈ K.space, ∃ z ∈ K.vertices, ∀ ℓ ∈ Λ, sign (ℓ z) = sign (ℓ x)) ∧
      ∀ s, s ∈ K.faces ↔ s.Nonempty ∧ (s : Set V) ⊆ K.vertices ∧
        ∀ a ∈ s, ∀ b ∈ s, SignLE Λ a b ∨ SignLE Λ b a := by
  set X : Set V := ⋃ u ∈ U, convexHull ℝ (u : Set V) with hXdef
  have hX : ∀ y ∈ X, ∀ x, SignLE Λ x y → x ∈ X := fun y hy x hxy => by
    obtain ⟨u, hu, hyu⟩ := mem_iUnion₂.1 hy
    exact mem_iUnion₂.2 ⟨u, hu, hΛ u hu y hyu x hxy⟩
  have hXc : IsCompact X := hU.isCompact_biUnion fun u _ => u.finite_toSet.isCompact_convexHull ℝ
  obtain ⟨Z, hZA, hZf, hZ, hinj⟩ := exists_representatives (Λ := Λ) (X := X) (A := A ∩ X)
    fun x hx => by
      obtain ⟨u, hu, hxu⟩ := mem_iUnion₂.1 hx
      obtain ⟨z, hz, h⟩ := hA u hu x hxu
      exact ⟨z, ⟨hz, hX x hx z (.of_sign_eq h)⟩, h⟩
  obtain ⟨K, hKX, hK⟩ := exists_complex_of_signLE hX
    (fun x _ u hu => exists_notMem_of_isCompact hXc x hu) (hZA.trans inter_subset_right) hZ hinj
  have hKZ : K.vertices = Z := by
    ext z
    rw [mem_vertices, hK]
    simp [SignLE.refl]
  refine ⟨K, ?_, hKX, hKZ ▸ hZA.trans inter_subset_left, fun s hs => ?_, fun x hx => ?_, hKZ ▸ hK⟩
  · exact (hZf.finite_subsets.preimage Finset.coe_injective.injOn).subset fun s hs =>
      ((hK s).1 hs).2.1
  · obtain ⟨hne, hsZ, hs⟩ := (hK s).1 hs
    obtain ⟨a, ha, htop⟩ := exists_greatest hne hs
    obtain ⟨u, hu, hau⟩ := mem_iUnion₂.1 (hZA (hsZ ha)).2
    exact ⟨u, hu, fun b hb => hΛ u hu a hau b (htop b hb)⟩
  · obtain ⟨z, hz, h, h'⟩ := hZ x (hKX ▸ hx)
    exact ⟨z, hKZ ▸ hz, fun ℓ hℓ => h.sign_eq h' hℓ⟩

variable [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]

/-- **Piecewise linear maps are simplicial on subdivisions.**  A map `f` between the polyhedra of
finite complexes `K` and `L` is piecewise linear exactly when there are subdivisions `K'` of `K` and
`L'` of `L` such that `f` is simplicial from `K'` to `L'`: it is affine on each simplex of `K'` and
takes its vertices to those of a simplex of `L'`. -/
theorem isPiecewiseLinear_iff_exists_subdivisions {K : SimplicialComplex ℝ V}
    {L : SimplicialComplex ℝ W} (hK : K.faces.Finite) (hL : L.faces.Finite)
    {f : K.space → L.space} :
    K.IsPiecewiseLinear L f ↔ ∃ (K' : SimplicialComplex ℝ V) (L' : SimplicialComplex ℝ W),
      K'.IsSubdivisionOf K ∧ L'.IsSubdivisionOf L ∧ ∀ s ∈ K'.faces, ∃ t ∈ L'.faces,
        ∃ a : V →ᵃ[ℝ] W, a '' (s : Set V) = t ∧
          ∀ x : K.space, (x : V) ∈ convexHull ℝ (s : Set V) → (f x : W) = a x := by
  classical
  constructor
  · rintro ⟨T, hTK, hTK', hfin, hT⟩
    have hsub : ∀ s ∈ T.faces, ∃ k ∈ K.faces,
        convexHull ℝ (s : Set V) ⊆ convexHull ℝ (k : Set V) := fun s hs => by
      obtain ⟨k, hk, b, hb⟩ := hTK' s hs
      refine ⟨k, hk, fun x hx => ?_⟩
      obtain ⟨h1, h2⟩ := hb ⟨x, T.convexHull_subset_space hs hx⟩ hx
      exact mem_of_eq_of_mem h1 h2
    have hTfin : T.faces.Finite := (hK.biUnion hfin).subset fun s hs => by
      obtain ⟨k, hk, hsk⟩ := hsub s hs
      exact mem_biUnion hk ⟨hs, hsk⟩
    choose! t ht a ha using hT
    -- the graph of `f`, simplex by simplex
    let A (s : Finset V) : V →ᵃ[ℝ] V × W := (AffineMap.id ℝ V).prod (a s)
    let g (s : Finset V) : Finset (V × W) := s.image (A s)
    have hg (s : Finset V) (p : V × W) : p ∈ convexHull ℝ (g s : Set (V × W)) ↔
        p.1 ∈ convexHull ℝ (s : Set V) ∧ p.2 = a s p.1 := by
      rw [Finset.coe_image, ← AffineMap.image_convexHull]
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨hx, rfl⟩
      · rintro ⟨hx, hp⟩
        exact ⟨p.1, hx, Prod.ext rfl hp.symm⟩
    have hgf {s : Finset V} (hs : s ∈ T.faces) {p : V × W}
        (hp : p ∈ convexHull ℝ (g s : Set (V × W))) :
        ∃ hx : p.1 ∈ K.space, p.2 = f ⟨p.1, hx⟩ := by
      obtain ⟨h1, h2⟩ := (hg s p).1 hp
      exact ⟨hTK ▸ T.convexHull_subset_space hs h1,
        h2.trans (ha s hs ⟨p.1, T.convexHull_subset_space hs h1⟩ h1).1.symm⟩
    -- the hyperplanes
    obtain ⟨Λ₁, hΛ₁⟩ := exists_functionals_cells (hTfin.image g) (by
      rintro _ ⟨s, hs, rfl⟩
      have h := ((T.indep hs).map' (A s) fun x y h => congrArg Prod.fst h).range
      exact h.mono fun p hp => by
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hp)
        exact ⟨⟨x, hx⟩, rfl⟩)
    obtain ⟨Λ₂, hΛ₂⟩ := exists_functionals_cells hL fun _ => L.indep
    obtain ⟨M, hM⟩ := exists_functionals_snd Λ₁
    let N := M ∪ Λ₂
    let Λ := Λ₁ ∪ N.image fun ν => ν.comp (LinearMap.snd ℝ V W).toAffineMap
    have hΛN {p q : V × W} (h : SignLE Λ p q) : SignLE N p.2 q.2 := fun ν hν =>
      h _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hν))
    -- the subdivision of the target, and the subdivision of the graph over it
    obtain ⟨L', hL'f, hL's, -, hL'sub, hL'v, hL'⟩ := exists_derived_complex (Λ := N) (A := univ) hL
      (fun u hu y hy x h => hΛ₂ u hu y hy x fun ℓ hℓ => h ℓ (Finset.mem_union_right _ hℓ))
      fun u hu x hx => ⟨x, trivial, fun _ _ => rfl⟩
    obtain ⟨G, hGf, hGs, hGv, hGsub, -, hG⟩ := exists_derived_complex (Λ := Λ)
      (A := {p | p.2 ∈ L'.vertices}) (hTfin.image g)
      (fun u hu y hy x h => hΛ₁ u hu y hy x fun ℓ hℓ => h ℓ (Finset.mem_union_left _ hℓ)) (by
        rintro _ ⟨s, hs, rfl⟩ p hp
        obtain ⟨hx, hpf⟩ := hgf hs hp
        obtain ⟨z, hz, hzp⟩ := hL'v p.2 (hL's ▸ hpf ▸ (f ⟨p.1, hx⟩).2)
        obtain ⟨x, hx⟩ := hM p.1 p.2 z fun μ hμ => (hzp μ (Finset.mem_union_left _ hμ)).symm
        refine ⟨(x, z), hz, fun ℓ hℓ => ?_⟩
        rcases Finset.mem_union.1 hℓ with hℓ | hℓ
        · exact (hx ℓ hℓ).symm
        · obtain ⟨ν, hν, rfl⟩ := Finset.mem_image.1 hℓ
          exact hzp ν hν)
    have hGp (p : V × W) : p ∈ G.space ↔ ∃ hx : p.1 ∈ K.space, p.2 = f ⟨p.1, hx⟩ := by
      rw [hGs, biUnion_image]
      refine ⟨fun hp => ?_, fun ⟨hx, hp⟩ => ?_⟩
      · obtain ⟨s, hs, hp⟩ := mem_iUnion₂.1 hp
        exact hgf hs hp
      · obtain ⟨s, hs, hxs⟩ := mem_space_iff.1 (hTK ▸ hx)
        exact mem_iUnion₂.2 ⟨s, hs, (hg s p).2 ⟨hxs, hp.trans
          (ha s hs ⟨p.1, T.convexHull_subset_space hs hxs⟩ hxs).1⟩⟩
    have hinj : InjOn (LinearMap.fst ℝ V W) G.space := fun p hp q hq h => by
      obtain ⟨hx, hp⟩ := (hGp p).1 hp
      obtain ⟨hy, hq⟩ := (hGp q).1 hq
      have h : p.1 = q.1 := h
      exact Prod.ext h (by simp only [hp, hq, h])
    have hface {C : Finset (V × W)} (hC : C ∈ G.faces) : ∃ s ∈ T.faces,
        ((C.image (LinearMap.fst ℝ V W) : Finset V) : Set V) ⊆ convexHull ℝ (s : Set V) ∧
          ∀ p ∈ C, p.2 = a s p.1 := by
      obtain ⟨_, ⟨s, hs, rfl⟩, hCs⟩ := hGsub C hC
      refine ⟨s, hs, fun x hx => ?_, fun p hp => ((hg s p).1 (hCs hp)).2⟩
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx)
      exact ((hg s p).1 (hCs hp)).1
    refine ⟨G.imageOfInjOn (LinearMap.fst ℝ V W) hinj, L', ⟨?_, ?_, fun k _ =>
      (G.finite_faces_imageOfInjOn _ hinj hGf).subset (sep_subset _ _)⟩, ⟨hL's, fun s hs => ?_,
      fun t _ => hL'f.subset (sep_subset _ _)⟩, ?_⟩
    · rw [space_imageOfInjOn]
      ext x
      exact ⟨fun ⟨p, hp, hpx⟩ => hpx ▸ ((hGp p).1 hp).1, fun hx =>
        ⟨(x, f ⟨x, hx⟩), (hGp _).2 ⟨hx, rfl⟩, rfl⟩⟩
    · rintro _ ⟨C, hC, rfl⟩
      obtain ⟨s, hs, hCs, -⟩ := hface hC
      obtain ⟨k, hk, hsk⟩ := hsub s hs
      exact ⟨k, hk, (convexHull_min hCs (convex_convexHull ℝ _)).trans hsk⟩
    · obtain ⟨t, ht, hst⟩ := hL'sub s hs
      exact ⟨t, ht, convexHull_min hst (convex_convexHull ℝ _)⟩
    · rintro _ ⟨C, hC, rfl⟩
      obtain ⟨s, hs, hCs, hCa⟩ := hface hC
      obtain ⟨hne, hCv, hch⟩ := (hG C).1 hC
      refine ⟨C.image Prod.snd, (hL' _).2 ⟨hne.image _, ?_, ?_⟩, a s, ?_, fun x hx => ?_⟩
      · rw [Finset.coe_image]
        exact image_subset_iff.2 (hCv.trans hGv)
      · simp only [Finset.forall_mem_image]
        exact fun p hp q hq => (hch p hp q hq).imp hΛN hΛN
      · rw [Finset.coe_image, Finset.coe_image, image_image]
        exact image_congr fun p hp => (hCa p hp).symm
      · have hxs := convexHull_min hCs (convex_convexHull ℝ _) hx
        exact (ha s hs ⟨x, T.convexHull_subset_space hs hxs⟩ hxs).1
  · rintro ⟨K', L', hK', hL', h⟩
    refine ⟨K', hK'.1, fun s hs => ?_, hK'.2.2, fun s hs => ?_⟩
    · obtain ⟨t, ht, hst⟩ := hK'.2.1 s hs
      exact ⟨t, ht, AffineMap.id ℝ V, fun x hx => ⟨rfl, hst hx⟩⟩
    · obtain ⟨t, ht, a, hat, hf⟩ := h s hs
      obtain ⟨u, hu, htu⟩ := hL'.2.1 t ht
      refine ⟨u, hu, a, fun x hx => ⟨hf _ hx, htu ?_⟩⟩
      rw [← hat, ← a.image_convexHull]
      exact mem_image_of_mem a hx

end Geometry.SimplicialComplex
