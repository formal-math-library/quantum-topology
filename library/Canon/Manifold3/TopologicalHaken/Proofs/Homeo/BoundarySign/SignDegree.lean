/-
The sign of a homeomorphism on the interior is its degree on the boundary.
-/
import Canon.Lemmas.Duality.Oriented.ProperDegree
import Canon.Lemmas.LowDimensionalTopology.BoundarySign.BoundaryNull
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.BoundarySign.ClassDegree
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.BoundarySign.InteriorSign
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Compressible.Reassembly.BallSign

/-!
# The sign on the interior and the degree on the boundary

A homeomorphism that has a sign for the orientations given by the signs of the tetrahedra has
that degree on each component of the boundary.  So for pieces the sign read from the pairing of
the boundary is the sign on the interiors.

## Main results

* `LowDimensionalTopology.BoundarySign.homologousRel_classChain_of_hasOrientationSign`.
* `LowDimensionalTopology.hasSign_iff_hasOrientationSign`.
-/

open AlgebraicTopology Set Topology
open LowDimensionalTopology.ListedGroup LowDimensionalTopology.BoundarySign
open Manifold3 (tetrahedraSpace IsTetrahedronList)
open NormalSurfaces (tetraList)
open Canon (manifoldInterior manifoldBoundary)

noncomputable section

namespace LowDimensionalTopology

namespace BoundarySign

/-- The image under the identity. -/
theorem singularChainPush_eq_self {X : Type} [TopologicalSpace X] {n : ℕ} {f : C(X, X)}
    (hf : ∀ x, f x = x) (z : singularChain X n) : singularChainPush n f z = z := by
  have h : singularSimplexMap n f = id :=
    funext fun ρ => SingularSimplex.ext_toMap fun t => hf _
  rw [singularChainPush, Finsupp.lmapDomain_apply, h, Finsupp.mapDomain_id]

variable {c c' : ℕ × List (List ℕ)} {s s' : List Bool}

/-- **A relative cycle of a signed homeomorphism is locally the multiple of the other.** -/
theorem homologousRel_push_of_hasOrientationSign {X Y : Type} [TopologicalSpace X]
    [TopologicalSpace Y] {h : X ≃ₜ Y} {Z : singularChain X 3} {Z' : singularChain Y 3}
    {O : singularChain (manifoldInterior 3 X) 3 → manifoldInterior 3 X → Prop}
    {O' : singularChain (manifoldInterior 3 Y) 3 → manifoldInterior 3 Y → Prop}
    (hO : IsOrientation O)
    (hZ : MapsOrientation (interiorInclusion X) O fun z p => HomologousRel {p}ᶜ z Z)
    (hZ' : MapsOrientation (interiorInclusion Y) O' fun z p => HomologousRel {p}ᶜ z Z')
    {u : ℤˣ} (hu : HasOrientationSign (interiorMap h) O O' u) {p : Y}
    (hp : p ∈ manifoldInterior 3 Y) :
    HomologousRel {p}ᶜ (singularChainPush 3 (h : C(X, Y)) Z) ((u : ℤ) • Z') := by
  obtain ⟨q, hq⟩ := (Canon.image_manifoldInterior h).symm.subset hp
  obtain ⟨N, hN, z, -, hz⟩ := hO.exists_nhds (⟨q, hq.1⟩ : manifoldInterior 3 X)
  have hzq := hz _ (mem_of_mem_nhds hN)
  have hpre : (h : C(X, Y)) ⁻¹' {p} = {q} := by
    rw [← hq.2]
    ext a
    exact h.injective.eq_iff
  have hloc : HomologousRel {q}ᶜ (singularChainPush 3 (interiorInclusion X) z) Z :=
    hZ z ⟨q, hq.1⟩ hzq
  rw [← hpre] at hloc
  have h1 := Oriented.homologousRel_push_preimage (f := (h : C(X, Y))) (S := {p}) hloc
  have h2' := hZ' ((u : ℤ) • singularChainPush 3 (interiorMap h) z) (interiorMap h ⟨q, hq.1⟩)
    (by rw [← Units.smul_def]; exact hu _ _ hzq)
  have hpq : interiorInclusion Y (interiorMap h ⟨q, hq.1⟩) = p := hq.2
  simp only [hpq] at h2'
  have h2 : HomologousRel {p}ᶜ (singularChainPush 3 (interiorInclusion Y)
      ((u : ℤ) • singularChainPush 3 (interiorMap h) z)) Z' := h2'
  rw [map_smul, ← singularChainPush_comp,
    show (interiorInclusion Y).comp (interiorMap h) = (h : C(X, Y)).comp (interiorInclusion X)
      from rfl, singularChainPush_comp] at h2
  have h3 := ((h1.zsmul (u : ℤ)).symm.trans h2).zsmul (u : ℤ)
  rwa [smul_smul, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_smul] at h3

/-- **A homeomorphism with a sign on the interiors has that degree on the boundary.** -/
theorem homologousRel_sideChain_of_hasOrientationSign [CompactSpace (tetrahedraSpace c')]
    (hd : IsTetrahedronList c) (hd' : IsTetrahedronList c')
    (hM' : TopManifold.IsTopologicalManifold 3 (tetrahedraSpace c'))
    (hb : boundsTest (tetraList c) s (sideList c) = true)
    (hb' : boundsTest (tetraList c') s' (sideList c') = true)
    {h : tetrahedraSpace c ≃ₜ tetrahedraSpace c'}
    {O : singularChain (manifoldInterior 3 (tetrahedraSpace c)) 3 →
      manifoldInterior 3 (tetrahedraSpace c) → Prop}
    {O' : singularChain (manifoldInterior 3 (tetrahedraSpace c')) 3 →
      manifoldInterior 3 (tetrahedraSpace c') → Prop}
    (hO : IsSignOrientation c s O) (hO' : IsSignOrientation c' s' O') {u : ℤˣ}
    (hu : HasOrientationSign (interiorMap h) O O' u)
    {G : C(tetrahedraSpace (c.1, sideList c), tetrahedraSpace (c'.1, sideList c'))}
    (hG : ∀ (p : tetrahedraSpace (c.1, sideList c)) (q : tetrahedraSpace c),
      (q : Fin (c.1 + 1) → ℝ) = (p : Fin (c.1 + 1) → ℝ) →
        (h q : Fin (c'.1 + 1) → ℝ) = G p) :
    HomologousRel ∅ (singularChainPush 2 G (sideChain c s)) ((u : ℤ) • sideChain c' s') := by
  have hsub : ∀ {d : ℕ × List (List ℕ)},
      tetrahedraSpace (d.1, sideList d) ⊆ tetrahedraSpace d :=
    fun {d} => tetrahedraSpace_subset (L := sideList d) fun m hm =>
      exists_superset_of_mem_sideList hm
  let f : C(tetrahedraSpace (c.1, sideList c), tetrahedraSpace c) :=
    ⟨Set.inclusion hsub, continuous_inclusion _⟩
  let f' : C(tetrahedraSpace (c'.1, sideList c'), tetrahedraSpace c') :=
    ⟨Set.inclusion hsub, continuous_inclusion _⟩
  let H : C(tetrahedraSpace c, tetrahedraSpace c') := h
  have hHf : H.comp f = f'.comp G := ContinuousMap.ext fun p => Subtype.ext (hG p _ rfl)
  have hrange : range f' = TopManifold.boundary 3 (tetrahedraSpace c') := by
    ext p
    constructor
    · rintro ⟨q, rfl⟩
      obtain ⟨b, hb, hbq⟩ := (tetrahedraSpace_sideList hM').subset q.2
      exact (Subtype.ext hbq : b = f' q) ▸ hb
    · intro hp
      exact ⟨⟨p, (tetrahedraSpace_sideList hM').symm.subset (mem_image_of_mem _ hp)⟩, rfl⟩
  have hbW : singularChainBoundary _ 3 (singularChainPush 3 H (signChain c s) -
      (u : ℤ) • signChain c' s') = singularChainPush 2 f'
        (singularChainPush 2 G (sideChain c s) - (u : ℤ) • sideChain c' s') := by
    rw [map_sub, map_smul, singularChainBoundary_singularChainPush,
      boundary_signChain hd hb f fun _ => rfl, boundary_signChain hd' hb' f' fun _ => rfl,
      map_sub, map_smul, ← singularChainPush_comp, hHf, singularChainPush_comp]
  have hint : ∀ p ∉ TopManifold.boundary 3 (tetrahedraSpace c'),
      p ∈ manifoldInterior 3 (tetrahedraSpace c') := fun p hp => not_not.1 fun hn =>
    hp (hM'.boundary_eq_other.symm.subset hn)
  obtain ⟨e, he⟩ := exists_boundary_eq_of_locally_null hM' hint f' (IsEmbedding.inclusion hsub)
    hrange hbW fun p hp =>
      (homologousRel_push_of_hasOrientationSign hO.1 hO.2 hO'.2 hu (hint p hp)).symm.sub_zero
  exact HomologousRel.symm ⟨e, 0, Submodule.zero_mem _, by rw [he, sub_zero]⟩

/-- **A homeomorphism with a sign on the interiors has that degree on each component.** -/
theorem homologousRel_classChain_of_hasOrientationSign [CompactSpace (tetrahedraSpace c')]
    (hd : IsTetrahedronList c) (hd' : IsTetrahedronList c')
    (hM' : TopManifold.IsTopologicalManifold 3 (tetrahedraSpace c'))
    (hb : boundsTest (tetraList c) s (sideList c) = true)
    (hb' : boundsTest (tetraList c') s' (sideList c') = true)
    (hS : IsSignedSurface c.1 (tetraList c) s (sideList c))
    (hS' : IsSignedSurface c'.1 (tetraList c') s' (sideList c'))
    {h : tetrahedraSpace c ≃ₜ tetrahedraSpace c'}
    {O : singularChain (manifoldInterior 3 (tetrahedraSpace c)) 3 →
      manifoldInterior 3 (tetrahedraSpace c) → Prop}
    {O' : singularChain (manifoldInterior 3 (tetrahedraSpace c')) 3 →
      manifoldInterior 3 (tetrahedraSpace c') → Prop}
    (hO : IsSignOrientation c s O) (hO' : IsSignOrientation c' s' O') {u : ℤˣ}
    (hu : HasOrientationSign (interiorMap h) O O' u)
    {g : tetrahedraSpace (c.1, sideList c) ≃ₜ tetrahedraSpace (c'.1, sideList c')}
    (hg : ∀ (p : tetrahedraSpace (c.1, sideList c)) (q : tetrahedraSpace c),
      (q : Fin (c.1 + 1) → ℝ) = (p : Fin (c.1 + 1) → ℝ) →
        (h q : Fin (c'.1 + 1) → ℝ) = g p)
    {v v' : ℕ} (hv : SameMember (c.1, sideList c) v v) (hv' : SameMember (c'.1, sideList c') v' v')
    (k : classSpace c.1 (sideList c) v ≃ₜ classSpace c'.1 (sideList c') v')
    (hk : ∀ p, classInclusion c'.1 (sideList c') v' (k p) =
      g (classInclusion c.1 (sideList c) v p)) :
    HomologousRel ∅ (singularChainPush 2 (k : C(classSpace c.1 (sideList c) v,
      classSpace c'.1 (sideList c') v')) (classChain hS v)) ((u : ℤ) • classChain hS' v') := by
  let G : C(tetrahedraSpace (c.1, sideList c), tetrahedraSpace (c'.1, sideList c')) := g
  have hsides := homologousRel_sideChain_of_hasOrientationSign hd hd' hM' hb hb' hO hO' hu
    (G := G) hg
  -- at a point of the component
  obtain ⟨-, -, m, hm, hvm, -⟩ := hv'
  have hv'0 : SameMember (c'.1, sideList c') v' v' :=
    ⟨(hS'.sorted m hm).2.2 _ hvm, (hS'.sorted m hm).2.2 _ hvm, m, hm, hvm, hvm⟩
  obtain ⟨hsort, h3, hle⟩ := hS'.sorted m hm
  have hmL : m ∈ classList c'.1 (sideList c') v' :=
    mem_classList.2 ⟨hm, v', hvm, [v'], isWalk_singleton.2 ⟨rfl, rfl, hv'0⟩⟩
  have hlab : ∀ i : Fin 3, SameMember (c'.1, classList c'.1 (sideList c') v') (m.getD i 0)
      (m.getD i 0) := fun i => ⟨hle _ (BoundarySign.getD_mem h3 i),
        hle _ (BoundarySign.getD_mem h3 i), m, hmL, BoundarySign.getD_mem h3 i,
        BoundarySign.getD_mem h3 i⟩
  set y₀ : classSpace c'.1 (sideList c') v' := labelVertex (hlab 0)
  set y₁ : classSpace c'.1 (sideList c') v' := labelVertex (hlab 1)
  have hy : y₁ ≠ y₀ := fun hy => by
    have h := congrFun (congrArg Subtype.val hy)
      ⟨m.getD (1 : Fin 3) 0, Nat.lt_succ_of_le (hlab 1).1⟩
    have hne : ¬ m.getD (1 : Fin 3) 0 = m.getD (0 : Fin 3) 0 := fun h =>
      absurd (BoundarySign.getD_injective hsort h3 h) (by decide)
    change (if m.getD (1 : Fin 3) 0 = m.getD (1 : Fin 3) 0 then (1 : ℝ) else 0) =
      if m.getD (1 : Fin 3) 0 = m.getD (0 : Fin 3) 0 then (1 : ℝ) else 0 at h
    rw [if_pos rfl, if_neg hne] at h
    exact one_ne_zero h
  obtain ⟨r, hr, hr1⟩ := exists_classRetraction hS' hv'0 y₁
  have hrpre : r ⁻¹' {y₀} = {classInclusion c'.1 (sideList c') v' y₀} := by
    ext q
    simp only [mem_preimage, mem_singleton_iff]
    refine ⟨fun hq => ?_, fun hq => hq ▸ hr y₀⟩
    have hj : Joined (labelVertex hv'0) q := not_not.1 fun hn => hy ((hr1 q hn).symm.trans hq)
    have hq' : (q : Fin (c'.1 + 1) → ℝ) ∈ classSpace c'.1 (sideList c') v' :=
      (mem_classSpace_iff hS' hv'0 q).2 hj
    exact congrArg (classInclusion c'.1 (sideList c') v') ((hr ⟨q, hq'⟩).symm.trans hq)
  let I := classInclusion c.1 (sideList c) v
  let I' := classInclusion c'.1 (sideList c') v'
  let K : C(classSpace c.1 (sideList c) v, classSpace c'.1 (sideList c') v') := k
  have hGI : G.comp I = I'.comp K := ContinuousMap.ext fun p => (hk p).symm
  have hGpre : G ⁻¹' {I' y₀} = {I (k.symm y₀)} := by
    ext q
    simp only [mem_preimage, mem_singleton_iff]
    rw [← k.apply_symm_apply y₀, show I' (k (k.symm y₀)) = g (I (k.symm y₀)) from hk _,
      k.apply_symm_apply]
    exact g.injective.eq_iff
  have hI := homologousRel_sideChain hS (k.symm y₀)
  rw [← hGpre] at hI
  have hpush := Oriented.homologousRel_push_preimage (f := G) (S := {I' y₀}) hI
  rw [← singularChainPush_comp, hGI, singularChainPush_comp] at hpush
  have hall : HomologousRel {I' y₀}ᶜ 
      (singularChainPush 2 I' (singularChainPush 2 K (classChain hS v)))
      ((u : ℤ) • singularChainPush 2 I' (classChain hS' v')) :=
    hpush.symm.trans ((HomologousRel.mono (empty_subset _) hsides).trans
      ((homologousRel_sideChain hS' y₀).zsmul _))
  rw [← hrpre] at hall
  have hdown := Oriented.homologousRel_push_preimage (f := r) (S := {y₀}) hall
  have hid : ∀ z, singularChainPush 2 r (singularChainPush 2 I' z) = z := fun z => by
    rw [← singularChainPush_comp]
    exact singularChainPush_eq_self hr z
  rw [map_smul, hid, hid] at hdown
  obtain ⟨d, -, hrel, hlocd, -⟩ := exists_degree_cupPairing hS hv hS' hv'0 k
  rw [hlocd (k.symm y₀) u (by rwa [k.apply_symm_apply])]
  exact hrel

end BoundarySign

variable {x y : PieceInput}

/-- **The sign of a homeomorphism of bordered pieces is its sign on the interiors.** -/
theorem hasSign_iff_hasOrientationSign (hx : IsPiece x) (hy : IsPiece y)
    (hne : sideList x.1 ≠ []) {h : x.space ≃ₜ y.space}
    {O : singularChain (manifoldInterior 3 x.space) 3 → manifoldInterior 3 x.space → Prop}
    {O' : singularChain (manifoldInterior 3 y.space) 3 → manifoldInterior 3 y.space → Prop}
    (hO : IsSignOrientation x.1 x.2.1 O) (hO' : IsSignOrientation y.1 y.2.1 O') {u : ℤˣ}
    (hu : HasOrientationSign (interiorMap h) O O' u) (e : Bool) :
    HasSign x y h e ↔ (u : ℤ) = signOf e := by
  have := hy.compactSpace
  have hdeg := fun (v v' : ℕ) hv hv' k hk =>
    homologousRel_classChain_of_hasOrientationSign hx.isTetrahedronList hy.isTetrahedronList
      hy.isTopologicalManifold hx.bounds hy.bounds hx.isSignedSurface
      hy.isSignedSurface hO hO' hu (hx.coe_sideMap hy h) (v := v) (v' := v') hv hv' k hk
  rw [hasSign_iff_forall_degree hx hy h e]
  refine ⟨fun H => ?_, fun hue v v' hv hv' k hk => hue ▸ hdeg v v' hv hv' k hk⟩
  obtain ⟨w, hw⟩ := List.exists_mem_of_ne_nil _ hne
  obtain ⟨-, h3, hle⟩ := hx.isSignedSurface.sorted w hw
  have ha := BoundarySign.getD_mem h3 0
  have hv : SameMember x.sides (w.getD 0 0) (w.getD 0 0) := ⟨hle _ ha, hle _ ha, w, hw, ha, ha⟩
  obtain ⟨n, rep, hmem, -, hrep⟩ := exists_classReps y.sides (sideList y.1)
  obtain ⟨j, hj, -⟩ := hrep (hx.sideMap hy h (labelVertex hv))
  obtain ⟨k, hk⟩ := exists_classHomeomorph hx.isSignedSurface hy.isSignedSurface
    (hx.sideMap hy h) hv (hmem j) hj
  obtain ⟨d, -, -, hloc, -⟩ :=
    exists_degree_cupPairing hx.isSignedSurface hv hy.isSignedSurface (hmem j) k
  have hvL := sameMember_classList (v := w.getD 0 0) hv
    ⟨[w.getD 0 0], isWalk_singleton.2 ⟨rfl, rfl, hv⟩⟩
  rw [hloc (labelVertex hvL) _ (HomologousRel.mono (empty_subset _)
      (H _ _ hv (hmem j) k hk)),
    hloc (labelVertex hvL) _ (HomologousRel.mono (empty_subset _)
      (hdeg _ _ hv (hmem j) k hk))]

end LowDimensionalTopology
