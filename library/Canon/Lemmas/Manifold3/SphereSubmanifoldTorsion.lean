/-
The first homology of a 3-manifold in the 3-sphere bounded by tori has no 2-torsion.
-/
import Canon.Lemmas.FundamentalGroup.Torus
import Canon.Lemmas.SingularHomology.Basic
import Canon.Lemmas.SingularHomology.DoubleMayerVietoris
import Canon.Lemmas.SingularHomology.HurewiczCovering
import Canon.Lemmas.SingularHomology.PairAdditivity
import Canon.Lemmas.SingularHomology.SphereHomology
import Canon.Lemmas.Surface.ClosedTypesUnique
import Canon.Lemmas.TopManifold.CollarInterior
import Canon.Lemmas.TopManifold.DomainImage
import Canon.Lemmas.Topology.IBundle
import Canon.Lemmas.Topology.IBundleHomotopyEquiv
import Canon.Manifold3.ToroidalBoundary
import Canon.Surface.Nonorientable
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Topology.Separation.Regular

/-!
# Manifolds bounded by tori in the 3-sphere

Let `f` embed a compact 3-manifold `P` with toroidal boundary in the 3-sphere.  Its interior goes
onto an open set which, with the complement of a shrunk copy of `P`, covers the sphere, the two
meeting in an open collar.  The sphere has no homology in degrees one and two and that of a torus
in degree one has no torsion, so by Mayer–Vietoris the first homology of `P` has no element of
order two.  In particular `P` is no interval bundle over a closed non-orientable surface.

## Main results

* `Manifold3.eq_one_of_sq_eq_one_of_isEmbedding_sphere`: no element of order two.
* `Manifold3.not_isIBundle_of_isEmbedding_sphere`: no such interval bundle.
-/

noncomputable section

open CategoryTheory AlgebraicTopology Set Topology Metric TopManifold SingularHomology
open scoped unitInterval

/-- The base of an interval bundle with a normal total space is Hausdorff. -/
theorem IsIBundle.t2Space_base {E B : Type*} [TopologicalSpace E] [TopologicalSpace B]
    [T2Space E] [CompactSpace E] {p : E → B} (hp : IsIBundle p) : T2Space B := by
  refine ⟨fun y z hyz => ?_⟩
  obtain ⟨U, V, hU, hV, hyU, hzV, hUV⟩ := normal_separation
    ((hp.isProperMap.isCompact_preimage (isCompact_singleton (x := y))).isClosed)
    ((hp.isProperMap.isCompact_preimage (isCompact_singleton (x := z))).isClosed)
    (disjoint_left.2 fun x (hx : p x = y) (hx' : p x = z) => hyz (hx.symm.trans hx'))
  refine ⟨(p '' Uᶜ)ᶜ, (p '' Vᶜ)ᶜ, (hp.isClosedMap _ hU.isClosed_compl).isOpen_compl,
    (hp.isClosedMap _ hV.isClosed_compl).isOpen_compl, fun ⟨x, hx, hxy⟩ => hx (hyU hxy),
    fun ⟨x, hx, hxz⟩ => hx (hzV hxz), disjoint_left.2 fun w hwU hwV => ?_⟩
  obtain ⟨x, rfl⟩ := hp.surjective w
  by_cases hxU : x ∈ U
  · exact hwV ⟨x, disjoint_left.1 hUV hxU, rfl⟩
  · exact hwU ⟨x, hxU, rfl⟩

namespace Manifold3

private abbrev S3 := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

private abbrev Z : ModuleCat.{0} ℤ := ModuleCat.of ℤ (ULift.{0} ℤ)

private abbrev H (n : ℕ) (X : Type) [TopologicalSpace X] : ModuleCat.{0} ℤ :=
  ((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj Z).obj (TopCat.of X)

/-- The first homology of the torus has no element of order two. -/
private theorem torus_eq_zero_of_two_nsmul (u : H 1 (Circle × Circle)) (hu : 2 • u = 0) :
    u = 0 := by
  have : ConnectedSpace Circle := Circle.exp_surjective.connectedSpace Circle.exp.continuous
  have : PathConnectedSpace Circle :=
    Circle.exp_surjective.pathConnectedSpace Circle.exp.continuous
  let φ := FundamentalGroup.torusEquiv (1 : Circle) (1 : Circle)
  let e : H 1 (Circle × Circle) ≃+ Additive (Multiplicative ℤ × Multiplicative ℤ) :=
    (Hurewicz.hurewiczAddEquiv (B₀ := Z) ULift.moduleEquiv ((1 : Circle), (1 : Circle))).symm.trans
      (MulEquiv.toAdditive
        (φ.abelianizationCongr.trans Abelianization.equivOfComm.symm))
  refine e.injective ?_
  have h := congrArg e hu
  rw [map_nsmul, map_zero] at h
  rw [map_zero]
  obtain ⟨⟨a, b⟩, hw⟩ : ∃ w : Multiplicative ℤ × Multiplicative ℤ, Additive.ofMul w = e u :=
    ⟨(e u).toMul, rfl⟩
  rw [← hw] at h ⊢
  have h1 : 2 • a.toAdd = 0 := congrArg (fun w : Additive (Multiplicative ℤ × Multiplicative ℤ) =>
    w.toMul.1.toAdd) h
  have h2 : 2 • b.toAdd = 0 := congrArg (fun w : Additive (Multiplicative ℤ × Multiplicative ℤ) =>
    w.toMul.2.toAdd) h
  have ha : a = 1 := Multiplicative.toAdd.injective (by simpa using h1)
  have hb : b = 1 := Multiplicative.toAdd.injective (by simpa using h2)
  rw [ha, hb]
  rfl

/-- The first homology of finitely many tori has no element of order two. -/
private theorem tori_eq_zero_of_two_nsmul {m : ℕ} (u : H 1 (Fin m × (Circle × Circle)))
    (hu : 2 • u = 0) : u = 0 := by
  classical
  let W : Fin m → Set (Fin m × (Circle × Circle)) := fun i => {i} ×ˢ univ
  have hW : ⋃ i, W i = univ := eq_univ_of_forall fun p => mem_iUnion.2 ⟨p.1, rfl, trivial⟩
  have hb := bijective_toModule_homologyMap_iUnion (R := ℤ) W
    (fun i j h => disjoint_left.2 fun p hp hq => h (hp.1.symm.trans hq.1))
    (fun i => ⟨W i, (isOpen_discrete _).prod isOpen_univ,
      inter_eq_left.2 (subset_iUnion W i)⟩) 1
  let piece : ∀ i, (singularChainComplexB ℤ (W i)).homology 1 ≃ₗ[ℤ] H 1 (Circle × Circle) :=
    fun i => singularHomologyLinearEquivOfHomeomorph Z 1
      ((Homeomorph.Set.prod ({i} : Set (Fin m)) (univ : Set (Circle × Circle))).trans
        ((Homeomorph.uniqueProd _ _).trans (Homeomorph.Set.univ (Circle × Circle))))
  let e := ((singularHomologyLinearEquivOfHomeomorph Z 1
    ((Homeomorph.Set.univ (Fin m × (Circle × Circle))).symm.trans
      (Homeomorph.setCongr hW.symm))).trans
      (LinearEquiv.ofBijective _ hb).symm).trans (DFinsupp.mapRange.linearEquiv piece)
  refine e.injective ?_
  rw [map_zero]
  refine DFinsupp.ext fun i => torus_eq_zero_of_two_nsmul _ ?_
  have h := congrArg (fun w => w i) (congrArg e hu)
  simpa using h

/-- **No element of order two.**  The abelianised group of a compact connected 3-manifold with
toroidal boundary in the 3-sphere has no element of order two. -/
theorem eq_one_of_sq_eq_one_of_isEmbedding_sphere {P : Type} [TopologicalSpace P] [CompactSpace P]
    [ConnectedSpace P] (hP : IsTopologicalManifold 3 P) (hbd : HasToroidalBoundary P) {f : P → S3}
    (hf : IsEmbedding f) (x : P) (a : Abelianization (FundamentalGroup P x)) (ha : a ^ 2 = 1) :
    a = 1 := by
  obtain ⟨m, ⟨φ⟩⟩ := hbd
  have := hP.pathConnectedSpace
  obtain ⟨k, hk, hk0, hkY, hop⟩ := exists_boundaryCollar hP
  obtain ⟨G, hG0, hG1, -⟩ := exists_push_off_boundary hP
  -- the image of the interior and the complement of the shrunk copy
  let ι : ↥(TopManifold.boundary 3 P)ᶜ → S3 := fun y => f y
  have hιi : Function.Injective ι := hf.injective.comp Subtype.val_injective
  have hιc : Continuous ι := hf.continuous.comp continuous_subtype_val
  have hcl : IsClosed (TopManifold.boundary 3 P) :=
    isClosed_boundary_of_forall_exists_chart fun x => hP.exists_halfSpace_chart x
  have hιo : IsOpenMap ι := isOpenMap_of_injective_of_euclidean_charts
    (fun y => by
      obtain ⟨ψ, hψ⟩ := (hP.2.2 (y : P)).resolve_right
        fun ⟨_, Φ, hΦ, h0⟩ => y.2 ⟨Φ, hΦ, h0⟩
      exact ⟨ψ.subtypeRestr (s := ⟨_, hcl.isOpen_compl⟩) ⟨y⟩, by simp [hψ]⟩)
    (fun z => ⟨chartAt (EuclideanSpace ℝ (Fin 3)) z, mem_chart_source _ z⟩) hιc hιi
  let A : Set S3 := range ι
  have hA : IsOpen A := hιo.isOpen_range
  let D : Set P := k '' {p | (p.2 : ℝ) < 1 / 2}
  have hD : IsOpen D := by
    have : D = k '' {p | (p.2 : ℝ) < 1} ∩ (k '' {p | (1 : ℝ) / 2 ≤ p.2})ᶜ := by
      ext z
      constructor
      · rintro ⟨p, hp, rfl⟩
        refine ⟨⟨p, lt_trans (show (p.2 : ℝ) < 1 / 2 from hp) (by norm_num), rfl⟩,
          fun ⟨q, hq, hqp⟩ => ?_⟩
        rw [hk.injective hqp] at hq
        exact absurd (show (p.2 : ℝ) < 1 / 2 from hp) (not_lt.2 hq)
      · rintro ⟨⟨p, -, rfl⟩, hn⟩
        exact ⟨p, show (p.2 : ℝ) < 1 / 2 from lt_of_not_ge fun h => hn ⟨p, h, rfl⟩, rfl⟩
    rw [this]
    exact hop.inter (hk.isClosedMap _ (isClosed_le continuous_const (by fun_prop))).isOpen_compl
  let B : Set S3 := (f '' Dᶜ)ᶜ
  have hB : IsOpen B := ((hD.isClosed_compl.isCompact.image hf.continuous).isClosed).isOpen_compl
  have hbdD : TopManifold.boundary 3 P ⊆ D := fun y hy =>
    ⟨(⟨y, hy⟩, 0), by show ((0 : I) : ℝ) < 1 / 2; norm_num, hk0 _⟩
  have hcov : A ∪ B = univ := eq_univ_of_forall fun z => by
    by_cases hz : z ∈ f '' Dᶜ
    · obtain ⟨p, hp, rfl⟩ := hz
      exact Or.inl ⟨⟨p, fun h => hp (hbdD h)⟩, rfl⟩
    · exact Or.inr hz
  have hsq : IsCoverSquare (A ∩ B) A B univ := ⟨hA, hB, rfl, hcov⟩
  -- the collar between them
  let J : Set ℝ := Ioo 0 (1 / 2)
  let q : ↥(TopManifold.boundary 3 P) × J → S3 :=
    fun p => f (k (p.1, ⟨p.2.1, p.2.2.1.le, p.2.2.2.le.trans (by norm_num)⟩))
  have hq : IsEmbedding q := (hf.comp hk.isEmbedding).comp
    (IsEmbedding.id.prodMap
      (IsEmbedding.subtypeVal.codRestrict I fun t : J => ⟨t.2.1.le, t.2.2.le.trans (by norm_num)⟩))
  have hqr : range q = A ∩ B := by
    ext z
    constructor
    · rintro ⟨⟨y, t⟩, rfl⟩
      have hne : k (y, ⟨t.1, t.2.1.le, t.2.2.le.trans (by norm_num)⟩) ∉ TopManifold.boundary 3 P :=
        fun h => t.2.1.ne' (congrArg Subtype.val (hkY _ _ h))
      refine ⟨⟨⟨_, hne⟩, rfl⟩, fun ⟨p, hp, hpz⟩ => ?_⟩
      rw [hf.injective hpz] at hp
      exact hp ⟨_, t.2.2, rfl⟩
    · rintro ⟨⟨⟨p, hp⟩, rfl⟩, hn⟩
      obtain ⟨⟨y, t⟩, ht, rfl⟩ : p ∈ D := by
        by_contra h
        exact hn ⟨p, h, rfl⟩
      refine ⟨(y, ⟨t, lt_of_le_of_ne t.2.1 fun h => hp ?_, ht⟩), rfl⟩
      rw [show t = 0 from Subtype.ext h.symm, hk0]
      exact y.2
  have : ContractibleSpace J := (convex_Ioo (0 : ℝ) (1 / 2)).contractibleSpace
    ⟨1 / 4, by norm_num⟩
  obtain ⟨eJ⟩ := ContractibleSpace.hequiv_unit J
  let eQ : ↥(A ∩ B) ≃ₜ ↥(TopManifold.boundary 3 P) × J :=
    (Homeomorph.setCongr hqr.symm).trans hq.toHomeomorph.symm
  let eT : ContinuousMap.HomotopyEquiv ↥(A ∩ B) (Fin m × (Circle × Circle)) :=
    eQ.toHomotopyEquiv.trans
      (((ContinuousMap.HomotopyEquiv.refl _).prodCongr eJ).trans
        ((Homeomorph.prodPUnit _).trans φ).toHomotopyEquiv)
  have hQ : ∀ z : subspaceHomology Z (A ∩ B) 1, 2 • z = 0 → z = 0 := fun z hz => by
    refine (singularHomologyLinearEquivOfHomotopyEquiv Z 1 eT).injective ?_
    rw [map_zero]
    exact tori_eq_zero_of_two_nsmul _ (by rw [← map_nsmul, hz, map_zero])
  -- the homology of the sphere
  have h2 : Subsingleton (subspaceHomology Z (univ : Set S3) 2) :=
    have := subsingleton_singularHomology_sphere (R := ℤ) (M := Z) (k := 2) (d := 3)
      two_ne_zero (by norm_num)
    (univHomologyEquiv Z 2).toEquiv.subsingleton
  have h1 : Subsingleton (subspaceHomology Z (univ : Set S3) 1) :=
    have := subsingleton_singularHomology_sphere (R := ℤ) (M := Z) (k := 1) (d := 3)
      one_ne_zero (by norm_num)
    (univHomologyEquiv Z 1).toEquiv.subsingleton
  have hAfree : ∀ u : subspaceHomology Z A 1, 2 • u = 0 → u = 0 := fun u hu => by
    obtain ⟨z, rfl, hz⟩ := (hsq.incl_eq_incl_iff Z 1 u 0).1 (Subsingleton.elim _ _)
    rw [← map_nsmul] at hu
    obtain ⟨w, hw⟩ := (hsq.exists_bd_eq_iff Z 1 (2 • z)).2
      ⟨hu, by rw [map_nsmul, hz, nsmul_zero]⟩
    rw [hQ z (by rw [← hw, Subsingleton.elim w 0, map_zero]), map_zero]
  -- pushing into the interior
  let g : C(P, A) := ⟨fun p => ⟨f (G (p, 1)), ⟨⟨_, hG1 p⟩, rfl⟩⟩,
    (hf.continuous.comp (by fun_prop)).subtype_mk _⟩
  let eA : ↥(TopManifold.boundary 3 P)ᶜ ≃ₜ A :=
    (IsEmbedding.mk (IsInducing.of_comp hιc continuous_id
      (hf.comp IsEmbedding.subtypeVal).isInducing) hιi).toHomeomorph
  let r : C(A, P) := ⟨fun z => (eA.symm z : P), by fun_prop⟩
  have hrg : (r.comp g).Homotopic (ContinuousMap.id P) := by
    have : r.comp g = ⟨fun p => G (p, 1), by fun_prop⟩ := ContinuousMap.ext fun p => by
      show ((eA.symm (g p) : ↥(TopManifold.boundary 3 P)ᶜ) : P) = _
      rw [show g p = eA ⟨_, hG1 p⟩ from rfl, eA.symm_apply_apply]
      rfl
    rw [this]
    refine ContinuousMap.Homotopic.symm ⟨⟨⟨fun p => G (p.2, p.1), by fun_prop⟩, hG0, fun _ => rfl⟩⟩
  let gm := (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj Z).map (TopCat.ofHom g)).hom
  let rm := (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj Z).map (TopCat.ofHom r)).hom
  have hinv : ∀ u, rm (gm u) = u := fun u => by
    show ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj Z).map (TopCat.ofHom g)) ≫
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj Z).map (TopCat.ofHom r))).hom u = u
    rw [← Functor.map_comp, singularHomologyFunctor_map_eq_of_homotopic Z 1
      (show (TopCat.ofHom g ≫ TopCat.ofHom r).hom.Homotopic (𝟙 (TopCat.of P) :).hom from hrg),
      CategoryTheory.Functor.map_id]
    rfl
  -- the fundamental group
  let η := Hurewicz.hurewiczAddEquiv (B₀ := Z) ULift.moduleEquiv x
  have h0 : η (Additive.ofMul a) = 0 := by
    rw [← hinv (η (Additive.ofMul a)), hAfree (gm (η (Additive.ofMul a))) (by
      rw [← map_nsmul, ← map_nsmul, ← ofMul_pow, ha, ofMul_one, map_zero, map_zero]), map_zero]
  exact Additive.ofMul.injective (η.injective (h0.trans (map_zero η).symm))

/-- **No interval bundle over a non-orientable surface.**  A compact connected 3-manifold with
toroidal boundary in the 3-sphere is not the total space of an interval bundle over a closed
non-orientable surface. -/
theorem not_isIBundle_of_isEmbedding_sphere {P : Type} [TopologicalSpace P] [T2Space P]
    [CompactSpace P] [ConnectedSpace P] (hP : IsTopologicalManifold 3 P)
    (hbd : HasToroidalBoundary P) {f : P → S3} (hf : IsEmbedding f) {F : Type*}
    [TopologicalSpace F] {n : ℕ} (hF : Surface.IsNonorientableOfGenus F n) (p : P → F) :
    ¬IsIBundle p := by
  intro hp
  have : CompactSpace F := hp.compactSpace_base
  have : T2Space F := hp.t2Space_base
  obtain ⟨e, he⟩ := hp.exists_homotopyEquiv
  obtain ⟨y, a, ha, hsq⟩ := hF.exists_abelianization_sq_eq_one
  obtain ⟨x, hx⟩ := hp.surjective y
  obtain rfl : e x = y := (he x).trans hx
  let ι := (FundamentalGroup.mulEquivOfHomotopyEquiv e x).symm.abelianizationCongr
  refine ha (ι.injective ?_)
  rw [map_one]
  exact eq_one_of_sq_eq_one_of_isEmbedding_sphere hP hbd hf x _ (by
    rw [← map_pow, hsq, map_one])

end Manifold3
