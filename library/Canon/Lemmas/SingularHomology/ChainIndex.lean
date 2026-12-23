/-
The index at a zero set of a chain whose boundary misses it.
-/
import Canon.Lemmas.AlgebraicTopology.LocalDetectionCompact
import Canon.Lemmas.AlgebraicTopology.RelChainClass
import Canon.Lemmas.AlgebraicTopology.RelChainClassMap
import Canon.Lemmas.Manifold.LocalCycle
import Canon.Lemmas.Manifold.LocalCycleConstancy
import Canon.Lemmas.Manifold.LocalSimplexFaces
import Canon.Lemmas.Manifold.LocalCyclePush
import Canon.Lemmas.SingularHomology.TorusDegree
import Canon.Lemmas.SingularHomology.ZeroSetClass
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The index of a chain at a zero set of three coordinates

Let `c = (U, f)` be a chart with values in `ℝ³` and zero set `Z`, and let `P` be a finite chain
of dimension three whose boundary misses `Z`.  By excision `P` has a class in the homology of
`U` relative to `U ∖ Z`, and `f` sends it to a multiple of the standard generator of the local
homology of `ℝ³` at zero: the index of `P` at `Z`.  It is the intersection number of `P` with
`Z`.

## Main definitions

* `AlgebraicTopology.stdOrientation`: the standard orientation of `ℝ³`.
* `AlgebraicTopology.localDegree`: the functional that is one on the positive local cycles.
* `AlgebraicTopology.ZeroSetChart.chainIndex`: the index.

## Main results

* `AlgebraicTopology.ZeroSetChart.chainIndex_add`,
  `AlgebraicTopology.ZeroSetChart.chainIndex_boundary`,
  `AlgebraicTopology.ZeroSetChart.chainIndex_eq_zero_of_mem`: it is additive, and kills boundaries
  and chains that miss the zero set.
* `AlgebraicTopology.ZeroSetChart.chainIndex_push`: naturality.
* `AlgebraicTopology.ZeroSetChart.chainIndex_push_eq_sum_sign`: the sum of the signs of the
  Jacobians.
-/

open CategoryTheory Module Set Filter
open scoped Manifold Topology

noncomputable section

namespace AlgebraicTopology

/-- The standard orientation of the manifold `ℝ³`. -/
def stdOrientation : Manifold.Orientation 𝓘(ℝ, Fin 3 → ℝ) (Fin 3 → ℝ) :=
  Manifold.Orientation.ofModel 𝓘(ℝ, Fin 3 → ℝ)
    ((Pi.basisFun ℝ (Fin 3)).reindex (finCongr (Module.finrank_fin_fun ℝ).symm)).orientation

/-- Two chains that represent the orientation at a point have the same class there. -/
theorem relChainClass_eq_of_isLocalCycleAt {z z' : singularChain (Fin 3 → ℝ) 3} {x : Fin 3 → ℝ}
    (hz : singularChainBoundary (Fin 3 → ℝ) 3 z ∈ singularChainsIn (Fin 3 → ℝ) {x}ᶜ 2)
    (h : Manifold.IsLocalCycleAt stdOrientation z x)
    (h' : Manifold.IsLocalCycleAt stdOrientation z' x) :
    relChainClass ({x}ᶜ : Set (Fin 3 → ℝ)) 3 z = relChainClass ({x}ᶜ : Set (Fin 3 → ℝ)) 3 z' :=
  relChainClass_eq_of_homologousRel hz
    (h.homologousRel (Module.finrank_fin_fun ℝ) BoundarylessManifold.isInteriorPoint h')

/-- A simplex around zero generates the local homology there and represents the standard
orientation. -/
theorem exists_simplex_isLocalCycleAt_zero :
    ∃ σ : C(stdSimplex ℝ (Fin 4), Fin 3 → ℝ),
      Manifold.IsLocalCycleAt stdOrientation
        (Finsupp.single (SingularSimplex.ofMap σ) (1 : ℤ)) (0 : Fin 3 → ℝ) ∧
      singularChainBoundary (Fin 3 → ℝ) 3 (Finsupp.single (SingularSimplex.ofMap σ) (1 : ℤ))
        ∈ singularChainsIn (Fin 3 → ℝ) {0}ᶜ 2 ∧
      ∀ z : singularChain (Fin 3 → ℝ) 3,
        singularChainBoundary (Fin 3 → ℝ) 3 z ∈ singularChainsIn (Fin 3 → ℝ) {0}ᶜ 2 →
          ∃ m : ℤ, HomologousRel {0}ᶜ z (Finsupp.single (SingularSimplex.ofMap σ) m) := by
  obtain ⟨b, hb, hloc⟩ := exists_stdSimplex_point_forall_homologousRel.{0} 2
  let a : Fin 4 → Fin 3 → ℝ := Fin.cons (fun i => -b i.succ)
    fun k i => (if k = i then 1 else 0) - b i.succ
  have ha : ∀ (t : stdSimplex ℝ (Fin 4)) (i : Fin 3),
      SingularSimplex.affine a t i = t i.succ - b i.succ := fun t i => by
    have hs : t 0 + ∑ k : Fin 3, t k.succ = 1 := by rw [← Fin.sum_univ_succ]; exact t.2.2
    rw [SingularSimplex.affine_apply, Finset.sum_apply, Fin.sum_univ_succ]
    simp only [a, Fin.cons_zero, Fin.cons_succ, Pi.smul_apply, smul_eq_mul, mul_sub, mul_ite,
      mul_one, mul_zero, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true,
      ← Finset.sum_mul]
    linear_combination -(b i.succ) * hs
  have hinj : Function.Injective (SingularSimplex.affine a) := fun t t' h => by
    have h1 : ∀ i : Fin 3, t i.succ = t' i.succ := fun i => by
      have := congrFun h i
      rw [ha, ha] at this
      linarith
    have hs : t 0 + ∑ k : Fin 3, t k.succ = 1 := by rw [← Fin.sum_univ_succ]; exact t.2.2
    have hs' : t' 0 + ∑ k : Fin 3, t' k.succ = 1 := by rw [← Fin.sum_univ_succ]; exact t'.2.2
    rw [Finset.sum_congr rfl fun k _ => h1 k] at hs
    have h0 : t 0 = t' 0 := by linarith
    exact Subtype.ext (funext fun k => Fin.cases h0 h1 k)
  have hb0 : SingularSimplex.affine a b = 0 := funext fun i => by simp [ha]
  have hnhds : range (SingularSimplex.affine a) ∈ 𝓝 (SingularSimplex.affine a b) := by
    rw [hb0]
    have hev : ∀ᶠ y : Fin 3 → ℝ in 𝓝 0, (∀ i, -b i.succ < y i) ∧ ∑ i, y i < b 0 := by
      refine ((Filter.eventually_all.2 fun i => ?_).and ?_)
      · exact (continuous_apply i).continuousAt.eventually (Ioi_mem_nhds
          (by simpa using hb i.succ : -b i.succ < (0 : Fin 3 → ℝ) i))
      · exact (continuous_finsetSum _ fun i _ => continuous_apply i).continuousAt.eventually
          (Iio_mem_nhds (by simpa using hb 0 : ∑ i, (0 : Fin 3 → ℝ) i < b 0))
    filter_upwards [hev] with y hy
    have hbs : b 0 + ∑ k : Fin 3, b k.succ = 1 := by rw [← Fin.sum_univ_succ]; exact b.2.2
    refine ⟨⟨Fin.cons (b 0 - ∑ i, y i) fun i => y i + b i.succ, ?_, ?_⟩, funext fun i => ?_⟩
    · exact fun k => Fin.cases (by simp; linarith [hy.2]) (fun i => by simp; linarith [hy.1 i]) k
    · rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, Finset.sum_add_distrib]
      linarith
    · rw [ha]
      show y i + b i.succ - b i.succ = y i
      ring
  set σ := SingularSimplex.affine a
  obtain ⟨-, hgen⟩ := hloc σ ((σ.continuous.isClosedEmbedding hinj).isEmbedding) hnhds
  rw [hb0] at hgen
  -- the simplex represents the orientation
  let e := (Pi.basisFun ℝ (Fin 3)).reindex (finCongr (Module.finrank_fin_fun ℝ).symm)
  have hσ : Manifold.IsLocalCycleAt stdOrientation
      (Finsupp.single (SingularSimplex.ofMap σ) (1 : ℤ)) (0 : Fin 3 → ℝ) :=
    Manifold.isLocalCycleAt_single_affineSimplexOn_of_eq (o := stdOrientation) (g := id)
      (Module.finrank_fin_fun ℝ) continuousOn_id univ_mem rfl
      BoundarylessManifold.isInteriorPoint (fun q _ h => h) (ContinuousLinearEquiv.refl ℝ _)
      (by rw [extChartAt_model_space_eq_id]; exact hasFDerivAt_id (0 : Fin 3 → ℝ)) a
      (fun t => mem_univ _) b hb hb0
      e (fun i k hk => by
        obtain rfl : k = (finCongr (Module.finrank_fin_fun ℝ) i).succ := Fin.ext (by simpa using hk)
        have he : e i = Pi.single (finCongr (Module.finrank_fin_fun ℝ) i) 1 := by
          rw [Module.Basis.reindex_apply, Pi.basisFun_apply]
          rfl
        refine he.trans (funext fun j => ?_)
        simp [a, Pi.single_apply, eq_comm])
      1 (Or.inl ⟨rfl, rfl⟩)
  have hbd : singularChainBoundary (Fin 3 → ℝ) 3 (Finsupp.single (SingularSimplex.ofMap σ) (1 : ℤ))
      ∈ singularChainsIn (Fin 3 → ℝ) {0}ᶜ 2 :=
    AlgebraicTopology.singularChainBoundary_single_affineSimplexOn_mem (X := Fin 3 → ℝ) (g := id)
      continuousOn_id a (fun t => mem_univ _) 1 fun t ⟨k, hk⟩ h0 => by
        have := congrArg (fun s : stdSimplex ℝ (Fin 4) => s k)
          (hinj ((h0 : SingularSimplex.affine a t = 0).trans hb0.symm))
        simp only [hk] at this
        exact (hb k).ne this
  exact ⟨σ, hσ, hbd, hgen⟩

/-- There is a functional on the local homology at zero that is one on the classes of the chains
that represent the standard orientation there. -/
theorem exists_localDegree :
    ∃ ε : relativeHomology ℤ (univ : Set (Fin 3 → ℝ)) ({0}ᶜ : Set (Fin 3 → ℝ))
        (subset_univ _) 3 →ₗ[ℤ] ℤ,
      ∀ z : singularChain (Fin 3 → ℝ) 3, Manifold.IsLocalCycleAt stdOrientation z 0 →
        ε (relChainClass ({0}ᶜ : Set (Fin 3 → ℝ)) 3 z) = 1 := by
  obtain ⟨σ, hσ, hbd, hgen⟩ := exists_simplex_isLocalCycleAt_zero
  obtain ⟨L'⟩ := relativeHomology.nonempty_linearEquiv_pi_compl_zero ℤ 3
  let L : relativeHomology ℤ (univ : Set (Fin 3 → ℝ)) ({0}ᶜ : Set (Fin 3 → ℝ))
    (subset_univ _) 3 →ₗ[ℤ] ℤ := L'.symm.toLinearMap
  obtain ⟨κ, hκ⟩ : ∃ κ, L κ = 1 := ⟨L' 1, L'.symm_apply_apply 1⟩
  obtain ⟨z, hz, rfl⟩ := exists_relChainClass_eq ({0}ᶜ : Set (Fin 3 → ℝ)) 2 κ
  obtain ⟨m, hm⟩ := hgen z hz
  let z₁ : singularChain (Fin 3 → ℝ) 3 := Finsupp.single (SingularSimplex.ofMap σ) (1 : ℤ)
  have hz₁ : Finsupp.single (SingularSimplex.ofMap σ) m = m • z₁ := by
    rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  have e1 := relChainClass_eq_of_homologousRel (n := 3) (z := z) hz hm
  have e3 := relChainClass_zsmul (n := 3) (z := z₁) hbd m
  rw [← hz₁] at e3
  have h1 := e1.trans e3
  have h2 : m * L (relChainClass ({0}ᶜ : Set (Fin 3 → ℝ)) 3 z₁) = 1 :=
    (map_zsmul L m _).symm.trans ((congrArg L h1.symm).trans hκ)
  have h4 : ∀ z' : singularChain (Fin 3 → ℝ) 3, Manifold.IsLocalCycleAt stdOrientation z' 0 →
      m * L (relChainClass ({0}ᶜ : Set (Fin 3 → ℝ)) 3 z') = 1 := fun z' hz' => by
    rw [← relChainClass_eq_of_isLocalCycleAt hbd hσ hz']
    exact h2
  exact ⟨(LinearMap.mulLeft ℤ m).comp L, h4⟩

/-- The functional on the local homology of `ℝ³` at zero that is one on the chains representing
the standard orientation. -/
def localDegree : relativeHomology ℤ (univ : Set (Fin 3 → ℝ)) ({0}ᶜ : Set (Fin 3 → ℝ))
    (subset_univ _) 3 →ₗ[ℤ] ℤ :=
  exists_localDegree.choose

/-- The degree of a chain that represents the standard orientation at zero is one. -/
theorem localDegree_relChainClass {z : singularChain (Fin 3 → ℝ) 3}
    (hz : Manifold.IsLocalCycleAt stdOrientation z 0) :
    localDegree (relChainClass ({0}ᶜ : Set (Fin 3 → ℝ)) 3 z) = 1 :=
  exists_localDegree.choose_spec z hz

namespace ZeroSetChart

variable {X X' : Type} [TopologicalSpace X] [TopologicalSpace X']
  (c : ZeroSetChart X (Fin 3 → ℝ))

/-- Excision into the neighbourhood of a chart followed by the coordinates. -/
def zeroSetMap : relativeHomology ℤ (univ : Set X) c.zeroSetᶜ (subset_univ _) 3 ⟶
    relativeHomology ℤ (univ : Set (Fin 3 → ℝ)) ({0}ᶜ : Set (Fin 3 → ℝ)) (subset_univ _) 3 :=
  haveI := c.isIso_map_incl ℤ 3
  inv (relativeHomology.map ℤ c.incl (subset_univ c.puncturedNhd)
      (subset_univ c.zeroSetᶜ) (mapsTo_univ c.incl univ) c.mapsTo_incl 3) ≫
    relativeHomology.map ℤ c.toMap (subset_univ c.puncturedNhd) (subset_univ _)
      (mapsTo_univ c.toMap univ) c.mapsTo_toMap 3

/-- The functional on the homology relative to the complement of the zero set of a chart:
excision, the coordinates, and the local degree. -/
def zeroSetDegree :
    relativeHomology ℤ (univ : Set X) c.zeroSetᶜ (subset_univ _) 3 →ₗ[ℤ] ℤ :=
  localDegree.comp c.zeroSetMap.hom

/-- The index of a chain at the zero set of a chart: the multiple of the positive local class into
which the class of the chain goes. -/
def chainIndex (P : singularChain X 3) : ℤ :=
  c.zeroSetDegree (relChainClass c.zeroSetᶜ 3 P)

/-- The index is additive on the chains whose boundaries miss the zero set. -/
theorem chainIndex_add {P P' : singularChain X 3}
    (hP : singularChainBoundary X 3 P ∈ singularChainsIn X c.zeroSetᶜ 2)
    (hP' : singularChainBoundary X 3 P' ∈ singularChainsIn X c.zeroSetᶜ 2) :
    c.chainIndex (P + P') = c.chainIndex P + c.chainIndex P' :=
  (congrArg c.zeroSetDegree (relChainClass_add hP hP')).trans (map_add c.zeroSetDegree _ _)

/-- The index commutes with integer multiples. -/
theorem chainIndex_zsmul {P : singularChain X 3}
    (hP : singularChainBoundary X 3 P ∈ singularChainsIn X c.zeroSetᶜ 2) (m : ℤ) :
    c.chainIndex (m • P) = m * c.chainIndex P := by
  have hz : ∀ j : ℤ, singularChainBoundary X 3 (j • P) ∈ singularChainsIn X c.zeroSetᶜ 2 :=
    fun j => by rw [map_zsmul]; exact Submodule.smul_mem _ _ hP
  have h0 : c.chainIndex 0 = 0 :=
    (congrArg c.zeroSetDegree relChainClass_zero).trans (map_zero c.zeroSetDegree)
  induction m using Int.induction_on with
  | zero => rw [zero_smul, zero_mul, h0]
  | succ j ih =>
    rw [add_smul, one_smul, c.chainIndex_add (hz _) hP, ih]
    ring
  | pred j ih =>
    have h := c.chainIndex_add (hz (-(j : ℤ) - 1)) hP
    rw [show (-(j : ℤ) - 1) • P + P = (-(j : ℤ)) • P by
      rw [sub_smul, one_smul, sub_add_cancel], ih] at h
    linarith

/-- Chains that are homologous relative to the complement of the zero set have the same index. -/
theorem chainIndex_eq_of_homologousRel {P P' : singularChain X 3}
    (hP : singularChainBoundary X 3 P ∈ singularChainsIn X c.zeroSetᶜ 2)
    (h : HomologousRel c.zeroSetᶜ P P') : c.chainIndex P = c.chainIndex P' :=
  congrArg c.zeroSetDegree (relChainClass_eq_of_homologousRel hP h)

/-- The index of zero is zero. -/
theorem chainIndex_zero : c.chainIndex 0 = 0 :=
  (congrArg c.zeroSetDegree relChainClass_zero).trans (map_zero c.zeroSetDegree)

/-- A chain that misses the zero set has index zero. -/
theorem chainIndex_eq_zero_of_mem {P : singularChain X 3}
    (hP : P ∈ singularChainsIn X c.zeroSetᶜ 3) : c.chainIndex P = 0 := by
  have hb : singularChainBoundary X 3 P ∈ singularChainsIn X c.zeroSetᶜ (3 - 1) :=
    singularChainBoundary_mem_singularChainsIn (S := c.zeroSetᶜ) (n := 3) (c := P) hP
  have h : HomologousRel c.zeroSetᶜ P (0 : singularChain X 3) := by
    refine ⟨0, -P, neg_mem hP, ?_⟩
    simp
  exact (c.chainIndex_eq_of_homologousRel hb h).trans c.chainIndex_zero

/-- A boundary has index zero. -/
theorem chainIndex_boundary (W : singularChain X 4) :
    c.chainIndex (singularChainBoundary X 4 W) = 0 := by
  refine (c.chainIndex_eq_of_homologousRel ?_ (P' := 0)
    ⟨-W, 0, Submodule.zero_mem _, ?_⟩).trans c.chainIndex_zero
  · rw [show singularChainBoundary X 3 (singularChainBoundary X 4 W) = 0 from
      Manifold.singularChainBoundary_boundary_eq_zero W]
    exact Submodule.zero_mem _
  · simp

/-- **Naturality.**  If `h` carries the neighbourhood of `c'` into that of `c`, pulls the map
back and the zero set into the neighbourhood of `c'`, the index of an image is the index of the
chain. -/
theorem chainIndex_push (c' : ZeroSetChart X' (Fin 3 → ℝ)) (h : C(X', X))
    (hU : MapsTo h c'.nhd c.nhd) (hf : ∀ y : c'.nhd, c'.toMap y = c.toMap ⟨h y, hU y.2⟩)
    (hZ : h ⁻¹' c.zeroSet ⊆ c'.nhd) {P : singularChain X' 3}
    (hP : singularChainBoundary X' 3 P ∈ singularChainsIn X' c'.zeroSetᶜ 2) :
    c.chainIndex (singularChainPush 3 h P) = c'.chainIndex P := by
  have := c.isIso_map_incl ℤ 3
  have := c'.isIso_map_incl ℤ 3
  let hU' : C(c'.nhd, c.nhd) := restrictPair h hU
  have hB : MapsTo h c'.zeroSetᶜ c.zeroSetᶜ := by
    intro x hx hhx
    refine hx ⟨⟨x, hZ hhx⟩, ?_, rfl⟩
    show c'.toMap _ = 0
    rw [hf]
    exact (c.mem_zeroSet_iff _).1 hhx
  have hB' : MapsTo hU' c'.puncturedNhd c.puncturedNhd := fun y hy => hB hy
  have hsq : relativeHomology.map ℤ c'.incl (subset_univ c'.puncturedNhd)
        (subset_univ c'.zeroSetᶜ) (mapsTo_univ c'.incl univ) c'.mapsTo_incl 3 ≫
      relativeHomology.map ℤ h (subset_univ c'.zeroSetᶜ) (subset_univ c.zeroSetᶜ)
        (mapsTo_univ h univ) hB 3 =
      relativeHomology.map ℤ hU' (subset_univ c'.puncturedNhd) (subset_univ c.puncturedNhd)
        (mapsTo_univ hU' univ) hB' 3 ≫
      relativeHomology.map ℤ c.incl (subset_univ c.puncturedNhd) (subset_univ c.zeroSetᶜ)
        (mapsTo_univ c.incl univ) c.mapsTo_incl 3 := by
    rw [← relativeHomology.map_comp, ← relativeHomology.map_comp]
    exact relativeHomology.map_congr ℤ rfl _ _ _ _ _ _ 3
  have hf' : relativeHomology.map ℤ hU' (subset_univ c'.puncturedNhd)
        (subset_univ c.puncturedNhd) (mapsTo_univ hU' univ) hB' 3 ≫
      relativeHomology.map ℤ c.toMap (subset_univ c.puncturedNhd) (subset_univ _)
        (mapsTo_univ c.toMap univ) c.mapsTo_toMap 3 =
      relativeHomology.map ℤ c'.toMap (subset_univ c'.puncturedNhd) (subset_univ _)
        (mapsTo_univ c'.toMap univ) c'.mapsTo_toMap 3 := by
    rw [← relativeHomology.map_comp]
    exact relativeHomology.map_congr ℤ (ContinuousMap.ext fun y => (hf y).symm) _ _ _ _ _ _ 3
  have key : relativeHomology.map ℤ h (subset_univ c'.zeroSetᶜ) (subset_univ c.zeroSetᶜ)
        (mapsTo_univ h univ) hB 3 ≫ c.zeroSetMap = c'.zeroSetMap := by
    rw [zeroSetMap, zeroSetMap, ← cancel_epi (relativeHomology.map ℤ c'.incl
      (subset_univ c'.puncturedNhd) (subset_univ c'.zeroSetᶜ) (mapsTo_univ c'.incl univ)
      c'.mapsTo_incl 3), ← Category.assoc, hsq, Category.assoc, IsIso.hom_inv_id_assoc,
      IsIso.hom_inv_id_assoc, hf']
  have h1 : c.zeroSetMap.hom (relChainClass c.zeroSetᶜ 3 (singularChainPush 3 h P)) =
      c'.zeroSetMap.hom (relChainClass c'.zeroSetᶜ 3 P) := by
    have h2 := map_relChainClass (S := c'.zeroSetᶜ) (T := c.zeroSetᶜ) (n := 3) (z := P) h hB hP
    rw [← h2, ← key]
    rfl
  simp only [chainIndex, zeroSetDegree, LinearMap.comp_apply]
  rw [h1]

/-- **Reversal.**  If the coordinates are reversed, the index changes its sign. -/
theorem chainIndex_neg (c' : ZeroSetChart X (Fin 3 → ℝ)) (hU : c'.nhd = c.nhd)
    (hf : ∀ y : c'.nhd, c'.toMap y = -c.toMap ⟨y, hU ▸ y.2⟩) (P : singularChain X 3) :
    c'.chainIndex P = -c.chainIndex P := by
  obtain ⟨U', hU', f', hZ'⟩ := c'
  dsimp only at hU hf
  subst hU
  let g : C(Fin 3 → ℝ, Fin 3 → ℝ) := ⟨fun x => -x, continuous_neg⟩
  have hg : MapsTo g ({0}ᶜ : Set (Fin 3 → ℝ)) ({0}ᶜ : Set (Fin 3 → ℝ)) :=
    fun x hx h0 => hx (neg_eq_zero.1 h0)
  have hdet : (-1 : Matrix (Fin 3) (Fin 3) ℝ).det < 0 := by
    rw [Matrix.det_neg, Fintype.card_fin, Matrix.det_one]
    norm_num
  have hneg := relativeHomology.map_mulVec_of_det_neg ℤ hdet (g := g)
    (fun x => by simp [g, Matrix.neg_mulVec]) hg
  rw [Fintype.card_fin] at hneg
  let c'' : ZeroSetChart X (Fin 3 → ℝ) := ⟨c.nhd, hU', f', hZ'⟩
  have := c.isIso_map_incl ℤ 3
  have := c''.isIso_map_incl ℤ 3
  have e : c''.zeroSet = c.zeroSet := by
    refine Set.Subset.antisymm ?_ ?_
    · rintro _ ⟨y, hy, rfl⟩
      exact ⟨y, neg_eq_zero.1 ((hf y).symm.trans hy), rfl⟩
    · rintro _ ⟨y, hy, rfl⟩
      exact ⟨y, (hf y).trans (neg_eq_zero.2 hy), rfl⟩
  have ep : c''.puncturedNhd = c.puncturedNhd := by
    show (c.incl ⁻¹' c''.zeroSet)ᶜ = (c.incl ⁻¹' c.zeroSet)ᶜ
    rw [e]
  have hid : MapsTo (ContinuousMap.id c.nhd) c.puncturedNhd c''.puncturedNhd :=
    fun y hy => ep.ge hy
  have hsq : relativeHomology.map ℤ (ContinuousMap.id c.nhd) (subset_univ c.puncturedNhd)
        (subset_univ c''.puncturedNhd) (mapsTo_univ _ univ) hid 3 ≫
      relativeHomology.map ℤ c''.toMap (subset_univ c''.puncturedNhd) (subset_univ _)
        (mapsTo_univ c''.toMap univ) c''.mapsTo_toMap 3 =
      relativeHomology.map ℤ c.toMap (subset_univ c.puncturedNhd) (subset_univ _)
        (mapsTo_univ c.toMap univ) c.mapsTo_toMap 3 ≫
      relativeHomology.map ℤ g (subset_univ _) (subset_univ _) (mapsTo_univ g univ) hg 3 := by
    rw [← relativeHomology.map_comp, ← relativeHomology.map_comp]
    exact relativeHomology.map_congr ℤ (ContinuousMap.ext fun y => hf y) _ _ _ _ _ _ 3
  have hid' : MapsTo (ContinuousMap.id X) c.zeroSetᶜ c''.zeroSetᶜ := fun x hx => by rwa [e]
  have hsq' : relativeHomology.map ℤ c.incl (subset_univ c.puncturedNhd)
        (subset_univ c.zeroSetᶜ) (mapsTo_univ c.incl univ) c.mapsTo_incl 3 ≫
      relativeHomology.map ℤ (ContinuousMap.id X) (subset_univ c.zeroSetᶜ)
        (subset_univ c''.zeroSetᶜ) (mapsTo_univ _ univ) hid' 3 =
      relativeHomology.map ℤ (ContinuousMap.id c.nhd) (subset_univ c.puncturedNhd)
        (subset_univ c''.puncturedNhd) (mapsTo_univ _ univ) hid 3 ≫
      relativeHomology.map ℤ c''.incl (subset_univ c''.puncturedNhd) (subset_univ c''.zeroSetᶜ)
        (mapsTo_univ c''.incl univ) c''.mapsTo_incl 3 := by
    rw [← relativeHomology.map_comp, ← relativeHomology.map_comp]
    exact relativeHomology.map_congr ℤ rfl _ _ _ _ _ _ 3
  have key : relativeHomology.map ℤ (ContinuousMap.id X) (subset_univ c.zeroSetᶜ)
        (subset_univ c''.zeroSetᶜ) (mapsTo_univ _ univ) hid' 3 ≫
      inv (relativeHomology.map ℤ c''.incl (subset_univ c''.puncturedNhd)
        (subset_univ c''.zeroSetᶜ) (mapsTo_univ c''.incl univ) c''.mapsTo_incl 3) ≫
      relativeHomology.map ℤ c''.toMap (subset_univ c''.puncturedNhd) (subset_univ _)
        (mapsTo_univ c''.toMap univ) c''.mapsTo_toMap 3 =
      -(inv (relativeHomology.map ℤ c.incl (subset_univ c.puncturedNhd) (subset_univ c.zeroSetᶜ)
        (mapsTo_univ c.incl univ) c.mapsTo_incl 3) ≫
      relativeHomology.map ℤ c.toMap (subset_univ c.puncturedNhd) (subset_univ _)
        (mapsTo_univ c.toMap univ) c.mapsTo_toMap 3) := by
    rw [← cancel_epi (relativeHomology.map ℤ c.incl (subset_univ c.puncturedNhd)
      (subset_univ c.zeroSetᶜ) (mapsTo_univ c.incl univ) c.mapsTo_incl 3), ← Category.assoc,
      hsq', Category.assoc, IsIso.hom_inv_id_assoc, hsq, hneg, Preadditive.comp_neg,
      Category.comp_id, Preadditive.comp_neg, IsIso.hom_inv_id_assoc]
  have h1 : ∀ (Z : Set X) (_ : Z = c.zeroSet)
      (hm : MapsTo (ContinuousMap.id X) c.zeroSetᶜ Zᶜ)
      (m : relativeHomology ℤ univ Zᶜ (subset_univ _) 3 ⟶
        relativeHomology ℤ univ ({0}ᶜ : Set (Fin 3 → ℝ)) (subset_univ _) 3),
      relativeHomology.map ℤ (ContinuousMap.id X) (subset_univ c.zeroSetᶜ) (subset_univ Zᶜ)
          (mapsTo_univ _ univ) hm 3 ≫ m = -c.zeroSetMap →
        localDegree (m.hom (relChainClass Zᶜ 3 P)) =
          -localDegree (c.zeroSetMap.hom (relChainClass c.zeroSetᶜ 3 P)) := by
    rintro Z rfl hm m h
    rw [relativeHomology.map_id, Category.id_comp] at h
    subst h
    exact map_neg localDegree _
  have h2 := h1 _ e hid' c''.zeroSetMap key
  exact ((LinearMap.comp_apply localDegree c''.zeroSetMap.hom _).trans h2).trans
    (congrArg Neg.neg (LinearMap.comp_apply localDegree c.zeroSetMap.hom _).symm)

/-- The index of a chain of the neighbourhood is the degree of its image under the coordinates. -/
theorem chainIndex_incl {P : singularChain c.nhd 3}
    (hP : singularChainBoundary c.nhd 3 P ∈ singularChainsIn c.nhd c.puncturedNhd (3 - 1)) :
    c.chainIndex (singularChainPush 3 c.incl P) =
      localDegree (relChainClass ({0}ᶜ : Set (Fin 3 → ℝ)) 3 (singularChainPush 3 c.toMap P)) := by
  have := c.isIso_map_incl ℤ 3
  have h1 := map_relChainClass (S := c.puncturedNhd) (T := c.zeroSetᶜ) (n := 3) (z := P)
    c.incl c.mapsTo_incl hP
  have h2 := map_relChainClass (S := c.puncturedNhd) (T := ({0}ᶜ : Set (Fin 3 → ℝ))) (n := 3)
    (z := P) c.toMap c.mapsTo_toMap hP
  simp only [chainIndex, zeroSetDegree, LinearMap.comp_apply]
  rw [← h1, ← h2, zeroSetMap, ← ModuleCat.comp_apply, IsIso.hom_inv_id_assoc]

end ZeroSetChart

/-- A small simplex around a point of an open set that represents the standard orientation at the
point, with the images of its interior under a differentiable map with invertible derivative. -/
theorem exists_small_simplex {U : Set (Fin 3 → ℝ)} (hU : IsOpen U) {q : Fin 3 → ℝ} (hq : q ∈ U) :
    ∃ a : Fin 4 → Fin 3 → ℝ,
      (∀ t : stdSimplex ℝ (Fin 4), SingularSimplex.affine a t ∈ U) ∧
      singularChainBoundary (Fin 3 → ℝ) 3 (affineChain (ContinuousMap.id _) a) ∈
        singularChainsIn (Fin 3 → ℝ) {q}ᶜ (3 - 1) ∧
      Manifold.IsLocalCycleAt stdOrientation (affineChain (ContinuousMap.id _) a) q ∧
      ∃ t₀ : stdSimplex ℝ (Fin 4), (∀ k, 0 < t₀ k) ∧ SingularSimplex.affine a t₀ = q ∧
        ∃ b : Basis (Fin (finrank ℝ (Fin 3 → ℝ))) ℝ (Fin 3 → ℝ),
          b.orientation = stdOrientation.toFun q ∧
          ∀ (i : Fin (finrank ℝ (Fin 3 → ℝ))) (k : Fin 4), (k : ℕ) = i + 1 → b i = a k - a 0 := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hU q hq
  let e : Basis (Fin 3) ℝ (Fin 3 → ℝ) := Pi.basisFun ℝ (Fin 3)
  let w : Basis (Fin 3) ℝ (Fin 3 → ℝ) :=
    e.isUnitSMul fun _ => (by positivity : r / 4 ≠ 0).isUnit
  have hw : ∀ i, w i = (r / 4) • e i := fun i => Module.Basis.isUnitSMul_apply _ i
  let a := frameSimplex w q
  have ha : ∀ t : stdSimplex ℝ (Fin 4), SingularSimplex.affine a t ∈ U := fun t => by
    refine hball (mem_ball_iff_norm.2 ((norm_affine_frameSimplex_sub_le w q t).trans_lt ?_))
    simp only [hw, e, Pi.basisFun_apply, norm_smul, Pi.norm_single, norm_one, mul_one,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ r / 4)]
    push_cast
    linarith
  obtain ⟨t₀, ht₀, h₀⟩ := exists_pos_affine_frameSimplex_eq w (p := q) (q := q) fun i => by
    simp; positivity
  have hbd : ∀ t : stdSimplex ℝ (Fin 4), (∃ k, t k = 0) → SingularSimplex.affine a t ≠ q := by
    rintro t ⟨k, hk⟩ ht
    exact (pos_of_affine_frameSimplex_eq w (p := q) (q := q) (fun i => by simp; positivity)
      ht k).ne' hk
  let b := w.reindex (finCongr (Module.finrank_fin_fun ℝ).symm)
  have hor : b.orientation = stdOrientation.toFun q := by
    show (w.reindex _).orientation = (e.reindex _).orientation
    rw [Module.Basis.orientation_reindex, Module.Basis.orientation_reindex]
    refine congrArg _ ((Module.Basis.orientation_eq_iff_det_pos w e).2 ?_)
    have hv : ∀ i, e i = (r / 4)⁻¹ • w i := fun i => by
      rw [hw, smul_smul, inv_mul_cancel₀ (by positivity), one_smul]
    rw [funext hv, AlternatingMap.map_smul_univ, w.det_self, smul_eq_mul, mul_one]
    positivity
  have hb : ∀ (i : Fin (finrank ℝ (Fin 3 → ℝ))) (k : Fin 4), (k : ℕ) = i + 1 →
      b i = a k - a 0 := fun i k hk => by
    obtain rfl : k = (finCongr (Module.finrank_fin_fun ℝ) i).succ := Fin.ext (by simpa using hk)
    rw [Module.Basis.reindex_apply, frameSimplex_succ_sub_zero]
    rfl
  refine ⟨a, ha, ?_, ?_, t₀, ht₀, h₀, b, hor, hb⟩
  · exact singularChainBoundary_single_affineSimplexOn_mem (g := id) continuousOn_id a
      (fun t => mem_univ (SingularSimplex.affine a t)) 1 fun t ht => hbd t ht
  · exact Manifold.isLocalCycleAt_single_affineSimplexOn_of_eq (o := stdOrientation) (g := id)
      (Module.finrank_fin_fun ℝ) continuousOn_id univ_mem rfl
      BoundarylessManifold.isInteriorPoint (fun _ _ h => h) (ContinuousLinearEquiv.refl ℝ _)
      (by rw [extChartAt_model_space_eq_id]; exact hasFDerivAt_id q) a (fun t => mem_univ _)
      t₀ ht₀ h₀ b (fun i k hk => hb i k hk) 1 (Or.inl ⟨hor, rfl⟩)

/-- The degree of the image of a positive simplex under a map with invertible derivative at its
only zero in the simplex is the sign of the Jacobian. -/
theorem localDegree_affineSimplexOn {D : Set (Fin 3 → ℝ)} {F : (Fin 3 → ℝ) → Fin 3 → ℝ}
    (hFc : ContinuousOn F D) {q : Fin 3 → ℝ} (hD : D ∈ 𝓝 q) (hq0 : F q = 0)
    (hinj : ∀ y ∈ D, F y = 0 → y = q) {L : (Fin 3 → ℝ) →L[ℝ] Fin 3 → ℝ}
    (hL : HasFDerivAt F L q) (hdet : L.det ≠ 0) (a : Fin 4 → Fin 3 → ℝ)
    (ha : ∀ t : stdSimplex ℝ (Fin 4), SingularSimplex.affine a t ∈ D)
    (t₀ : stdSimplex ℝ (Fin 4)) (ht₀ : ∀ k, 0 < t₀ k) (h₀ : SingularSimplex.affine a t₀ = q)
    (b : Basis (Fin (finrank ℝ (Fin 3 → ℝ))) ℝ (Fin 3 → ℝ))
    (hor : b.orientation = stdOrientation.toFun q)
    (hb : ∀ (i : Fin (finrank ℝ (Fin 3 → ℝ))) (k : Fin 4), (k : ℕ) = i + 1 → b i = a k - a 0)
    (hbd : singularChainBoundary (Fin 3 → ℝ) 3
      (Finsupp.single (affineSimplexOn hFc a ha) (1 : ℤ)) ∈
        singularChainsIn (Fin 3 → ℝ) {0}ᶜ (3 - 1)) :
    localDegree (relChainClass ({0}ᶜ : Set (Fin 3 → ℝ)) 3
      (Finsupp.single (affineSimplexOn hFc a ha) (1 : ℤ))) = (SignType.sign L.det : ℤ) := by
  let Le : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ) := L.toContinuousLinearEquivOfDetNeZero hdet
  let b' : Basis (Fin (finrank ℝ (Fin 3 → ℝ))) ℝ (Fin 3 → ℝ) := b.map Le.toLinearEquiv
  have hor' : b'.orientation = b.orientation ↔ 0 < L.det := by
    rw [eq_comm, Module.Basis.orientation_eq_iff_det_pos]
    show 0 < b.det ((L : (Fin 3 → ℝ) →ₗ[ℝ] Fin 3 → ℝ) ∘ b) ↔ _
    rw [Module.Basis.det_comp, b.det_self, mul_one]
  obtain ⟨c, hc, hsign⟩ : ∃ c : ℤ,
      (b'.orientation = stdOrientation.toFun 0 ∧ c = 1 ∨
        b'.orientation = -stdOrientation.toFun 0 ∧ c = -1) ∧
      c = (SignType.sign L.det : ℤ) := by
    have h0 : stdOrientation.toFun q = stdOrientation.toFun 0 := rfl
    rcases lt_or_gt_of_ne hdet with h | h
    · refine ⟨-1, Or.inr ⟨?_, rfl⟩, by rw [sign_neg h]; rfl⟩
      rcases Module.Basis.orientation_eq_or_eq_neg b' (stdOrientation.toFun 0) with h' | h'
      · exact absurd (hor'.1 (h'.symm.trans (h0.symm.trans hor.symm))) (not_lt.2 h.le)
      · rw [h']
        exact (neg_neg b'.orientation).symm
    · exact ⟨1, Or.inl ⟨(hor'.2 h).trans (hor.trans h0), rfl⟩, by rw [sign_pos h]; rfl⟩
  have hb' : ∀ (i : Fin (finrank ℝ (Fin 3 → ℝ))) (k : Fin 4), (k : ℕ) = i + 1 →
      b' i = Le (a k - a 0) :=
    fun i k hk => (Module.Basis.map_apply _ _ _).trans (congrArg Le (hb i k hk))
  have hloc := Manifold.isLocalCycleAt_single_affineSimplexOn_of_eq (o := stdOrientation)
    (Module.finrank_fin_fun ℝ) hFc hD hq0 BoundarylessManifold.isInteriorPoint hinj Le
    (by rw [extChartAt_model_space_eq_id]; exact hL) a ha t₀ ht₀ h₀ b' hb' c hc
  have h1 := localDegree_relChainClass hloc
  have hsmul : Finsupp.single (affineSimplexOn hFc a ha) c =
      c • (Finsupp.single (affineSimplexOn hFc a ha) (1 : ℤ) : singularChain (Fin 3 → ℝ) 3) := by
    rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  have h2 := relChainClass_zsmul (S := ({0}ᶜ : Set (Fin 3 → ℝ))) (n := 3)
    (z := Finsupp.single (affineSimplexOn hFc a ha) (1 : ℤ)) hbd c
  rw [← hsmul] at h2
  have h3 : c * localDegree (relChainClass ({0}ᶜ : Set (Fin 3 → ℝ)) 3
      (Finsupp.single (affineSimplexOn hFc a ha) (1 : ℤ))) = 1 :=
    (map_zsmul localDegree c _).symm.trans ((congrArg localDegree h2.symm).trans h1)
  rw [← hsign]
  rcases hc with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> linarith

namespace ZeroSetChart

variable {X : Type} [TopologicalSpace X] (c : ZeroSetChart X (Fin 3 → ℝ))

/-- **The sum of the signs of the Jacobians.**  Let `G` carry a chain `z` of `ℝ³` to `X`, let
the finite set `T` be the preimage of the zero set, let `z` represent the standard orientation
at the points of `T`, and let the coordinates read through `G` have invertible derivatives
there.  The index of the image is the sum of the signs of their determinants. -/
theorem chainIndex_push_eq_sum_sign (G : C(Fin 3 → ℝ, X)) (T : Finset (Fin 3 → ℝ))
    (hT : ∀ y, G y ∈ c.zeroSet ↔ y ∈ T) (F : (Fin 3 → ℝ) → Fin 3 → ℝ)
    (hF : ∀ y (hy : G y ∈ c.nhd), c.toMap ⟨G y, hy⟩ = F y)
    (L : (Fin 3 → ℝ) → (Fin 3 → ℝ) →L[ℝ] Fin 3 → ℝ) (hL : ∀ q ∈ T, HasFDerivAt F (L q) q)
    (hdet : ∀ q ∈ T, (L q).det ≠ 0) {z : singularChain (Fin 3 → ℝ) 3}
    (hz : singularChainBoundary (Fin 3 → ℝ) 3 z ∈ singularChainsIn (Fin 3 → ℝ) (↑T)ᶜ (3 - 1))
    (hzl : ∀ q ∈ T, Manifold.IsLocalCycleAt stdOrientation z q) :
    c.chainIndex (singularChainPush 3 G z) = ∑ q ∈ T, (SignType.sign (L q).det : ℤ) := by
  classical
  -- the chart read through `G`
  let U : Set (Fin 3 → ℝ) := G ⁻¹' c.nhd
  have hU : IsOpen U := c.isOpen_nhd.preimage G.continuous
  let f : C(U, Fin 3 → ℝ) := ⟨fun y => c.toMap ⟨G y, y.2⟩, by fun_prop⟩
  have hZ : Subtype.val '' (f ⁻¹' {0}) = (T : Set (Fin 3 → ℝ)) := by
    ext y
    constructor
    · rintro ⟨⟨y, hy⟩, h0, rfl⟩
      exact (hT y).1 ((c.mem_zeroSet_iff hy).2 h0)
    · intro hy
      have h := (hT y).2 hy
      exact ⟨⟨y, c.zeroSet_subset h⟩, (c.mem_zeroSet_iff _).1 h, rfl⟩
  let d : ZeroSetChart (Fin 3 → ℝ) (Fin 3 → ℝ) :=
    ⟨U, hU, f, by rw [hZ]; exact T.finite_toSet.isClosed⟩
  have hdZ : d.zeroSet = (T : Set (Fin 3 → ℝ)) := hZ
  rw [c.chainIndex_push d G (fun y hy => hy) (fun y => rfl)
    (fun y hy => c.zeroSet_subset hy) (by rw [hdZ]; exact hz)]
  -- small simplices at the points
  have hV : ∀ q ∈ T, IsOpen (U \ ↑(T.erase q)) ∧ q ∈ U \ ↑(T.erase q) := fun q hq =>
    ⟨hU.sdiff (T.erase q).finite_toSet.isClosed, c.zeroSet_subset ((hT q).2 hq), by simp⟩
  choose a ha hbd hloc t₀ ht₀ h₀ b hor hb using fun q (hq : q ∈ T) =>
    exists_small_simplex (hV q hq).1 (hV q hq).2
  let τ : ↥T → singularChain (Fin 3 → ℝ) 3 := fun q => affineChain (ContinuousMap.id _) (a q q.2)
  have hmiss : ∀ q p : ↥T, q ≠ p → τ q ∈ singularChainsIn (Fin 3 → ℝ) {(p : Fin 3 → ℝ)}ᶜ 3 :=
    fun q p hqp => single_mem_singularChainsIn_of_forall_mem _ (fun t ht => by
      rw [SingularSimplex.affineSimplex, SingularSimplex.toMap_ofMap] at ht
      refine (ha q q.2 t).2 ?_
      rw [show SingularSimplex.affine (a q q.2) t = (p : Fin 3 → ℝ) from ht]
      exact Finset.mem_coe.2 (Finset.mem_erase.2 ⟨fun h => hqp (Subtype.ext h.symm), p.2⟩)) 1
  have hτbd : ∀ q : ↥T, singularChainBoundary (Fin 3 → ℝ) 3 (τ q) ∈
      singularChainsIn (Fin 3 → ℝ) (↑T)ᶜ (3 - 1) := fun q => by
    refine singularChainBoundary_single_affineSimplexOn_mem (g := id) continuousOn_id (a q q.2)
      (fun t => mem_univ (SingularSimplex.affine (a q q.2) t)) 1 fun t ht h => ?_
    have h' := (ha q q.2 t).2
    rw [Finset.mem_coe, Finset.mem_erase] at h'
    have hq : SingularSimplex.affine (a q q.2) t = q := by
      by_contra hne
      exact h' ⟨hne, h⟩
    obtain ⟨k, hk⟩ := ht
    exact (Manifold.eq_of_affine_eq_of_linearIndependent (a := a q q.2) (by
      rw [show (fun i : Fin 3 => a q q.2 i.succ - a q q.2 0) =
          b q q.2 ∘ finCongr (Module.finrank_fin_fun ℝ).symm from
        funext fun i => (hb q q.2 _ i.succ (by simp)).symm]
      exact (b q q.2).linearIndependent.comp _ (Equiv.injective _))
      (hq.trans (h₀ q q.2).symm) k).trans_ne (ht₀ q q.2 k).ne' hk
  -- the chain is homologous to their sum
  let w : singularChain (Fin 3 → ℝ) 3 := z - ∑ q, τ q
  have hw : HomologousRel (↑T : Set (Fin 3 → ℝ))ᶜ w 0 := by
    let e : C(Fin 3 → ℝ, EuclideanSpace ℝ (Fin 3)) :=
      ⟨(EuclideanSpace.equiv (Fin 3) ℝ).symm, ContinuousLinearEquiv.continuous _⟩
    let e' : C(EuclideanSpace ℝ (Fin 3), Fin 3 → ℝ) :=
      ⟨EuclideanSpace.equiv (Fin 3) ℝ, ContinuousLinearEquiv.continuous _⟩
    have hA : (T.image e : Set (EuclideanSpace ℝ (Fin 3))) =
        ⋃ K ∈ (T.image e).image (fun x => ({x} : Set (EuclideanSpace ℝ (Fin 3)))), K := by
      ext x
      simp [eq_comm]
    have hdetect := (isLocallyDetected_biUnion_convex (n := 3)
      ((T.image e).image fun x => ({x} : Set (EuclideanSpace ℝ (Fin 3)))) (by
        simp only [Finset.mem_image]
        rintro K ⟨x, -, rfl⟩
        exact ⟨isCompact_singleton, convex_singleton x⟩)).2
    rw [← hA] at hdetect
    have hwb : singularChainBoundary (Fin 3 → ℝ) 3 w ∈
        singularChainsIn (Fin 3 → ℝ) (↑T)ᶜ (3 - 1) := by
      rw [map_sub, map_sum]
      exact Submodule.sub_mem _ hz (Submodule.sum_mem _ fun q _ => hτbd q)
    have hpt : ∀ q ∈ T, HomologousRel ({q}ᶜ : Set (Fin 3 → ℝ)) w 0 := by
      intro q hq
      have h1 : HomologousRel ({q}ᶜ : Set (Fin 3 → ℝ)) z (τ ⟨q, hq⟩) :=
        (hzl q hq).homologousRel (Module.finrank_fin_fun ℝ)
          BoundarylessManifold.isInteriorPoint (hloc q hq)
      have h2 : HomologousRel ({q}ᶜ : Set (Fin 3 → ℝ))
          (∑ p ∈ Finset.univ.erase (⟨q, hq⟩ : ↥T), τ p) 0 :=
        HomologousRel.of_mem (Submodule.sum_mem _ fun p hp =>
          hmiss p ⟨q, hq⟩ (Finset.ne_of_mem_erase hp))
      have h3 := (h1.add (HomologousRel.refl _ (-τ ⟨q, hq⟩))).add h2.neg
      convert h3 using 1
      · simp only [w, ← Finset.add_sum_erase _ τ (Finset.mem_univ (⟨q, hq⟩ : ↥T))]
        abel
      · abel
    have hinj : Function.Injective e := (EuclideanSpace.equiv (Fin 3) ℝ).symm.injective
    have hinj' : Function.Injective e' := (EuclideanSpace.equiv (Fin 3) ℝ).injective
    have hbde : singularChainBoundary _ 3 (singularChainPush 3 e w) ∈
        singularChainsIn _ (↑(T.image e))ᶜ (3 - 1) := by
      rw [singularChainBoundary_singularChainPush]
      refine singularChainPush_mem_singularChainsIn (S := (↑T)ᶜ) _ e (fun y hy => ?_) hwb
      simpa [Finset.coe_image, hinj.eq_iff] using hy
    have h := hdetect (singularChainPush 3 e w) hbde fun x hx => by
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx)
      have := (hpt q hq).singularChainPush_compl hinj
      rwa [image_singleton, map_zero] at this
    have h' := h.singularChainPush_compl hinj'
    have hid : e'.comp e = ContinuousMap.id _ :=
      ContinuousMap.ext fun y => (EuclideanSpace.equiv (Fin 3) ℝ).apply_symm_apply y
    have hpid : singularChainPush 3 (ContinuousMap.id (Fin 3 → ℝ)) w = w := by
      rw [singularChainPush, Finsupp.lmapDomain_apply, show singularSimplexMap 3
        (ContinuousMap.id (Fin 3 → ℝ)) = id from
          funext fun s => SingularSimplex.ext_toMap fun _ => rfl, Finsupp.mapDomain_id]
    rwa [map_zero, ← singularChainPush_comp, hid, hpid, Finset.coe_image,
      ← image_comp, show e' ∘ e = id from congrArg DFunLike.coe hid, image_id] at h'
  have hzτ : HomologousRel d.zeroSetᶜ z (∑ q, τ q) := by
    rw [hdZ]
    exact (HomologousRel.of_sub (c := ∑ q, τ q) hw).symm
  rw [d.chainIndex_eq_of_homologousRel (by rw [hdZ]; exact hz) hzτ]
  have hsum : ∀ s : Finset ↥T, d.chainIndex (∑ q ∈ s, τ q) = ∑ q ∈ s, d.chainIndex (τ q) ∧
      singularChainBoundary (Fin 3 → ℝ) 3 (∑ q ∈ s, τ q) ∈
        singularChainsIn (Fin 3 → ℝ) d.zeroSetᶜ (3 - 1) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty, map_zero]
      exact ⟨d.chainIndex_zero, Submodule.zero_mem _⟩
    | insert q s hq ih =>
      have hb' : singularChainBoundary (Fin 3 → ℝ) 3 (τ q) ∈
          singularChainsIn (Fin 3 → ℝ) d.zeroSetᶜ (3 - 1) := by rw [hdZ]; exact hτbd q
      rw [Finset.sum_insert hq, Finset.sum_insert hq, map_add]
      exact ⟨by rw [d.chainIndex_add hb' ih.2, ih.1], Submodule.add_mem _ hb' ih.2⟩
  rw [(hsum Finset.univ).1, ← Finset.sum_coe_sort T fun q => (SignType.sign (L q).det : ℤ)]
  refine Finset.sum_congr rfl fun q _ => ?_
  -- one simplex
  let σ : C(stdSimplex ℝ (Fin 4), U) :=
    ⟨fun t => ⟨SingularSimplex.affine (a q q.2) t, (ha q q.2 t).1⟩, by fun_prop⟩
  let P : singularChain U 3 := Finsupp.single (SingularSimplex.ofMap σ) 1
  have hPi : singularChainPush 3 d.incl P = τ q := singularChainPush_single 3 _ _ 1
  have hPbd : singularChainBoundary U 3 P ∈ singularChainsIn U d.puncturedNhd (3 - 1) := by
    refine mem_singularChainsIn_of_singularChainPush_mem (f := d.incl) Subtype.val_injective ?_
    have h1 : singularChainBoundary U 3 P ∈ singularChainsIn U univ (3 - 1) :=
      (mem_singularChainsIn_iff _).2 fun _ _ _ => mem_univ _
    have h2 := singularChainPush_mem_singularChainsIn (3 - 1) d.incl
      (T := range d.incl) (fun y _ => mem_range_self y) h1
    have h3 : singularChainPush (3 - 1) d.incl (singularChainBoundary U 3 P) ∈
        singularChainsIn (Fin 3 → ℝ) d.zeroSetᶜ (3 - 1) := by
      rw [← singularChainBoundary_singularChainPush, hPi, hdZ]
      exact hτbd q
    refine (mem_singularChainsIn_iff _).2 fun σ hσ t => ?_
    obtain ⟨y, hy⟩ := (mem_singularChainsIn_iff _).1 h2 σ hσ t
    exact ⟨y, fun hy' => (mem_singularChainsIn_iff _).1 h3 σ hσ t (hy ▸ hy'), hy⟩
  rw [← hPi, d.chainIndex_incl hPbd]
  have hFa : ∀ y ∈ U \ ↑(T.erase (q : Fin 3 → ℝ)), F y = 0 → y = q := fun y hy h0 => by
    by_contra hne
    exact hy.2 (Finset.mem_coe.2 (Finset.mem_erase.2
      ⟨hne, (hT y).1 ((c.mem_zeroSet_iff hy.1).2 ((hF y hy.1).trans h0))⟩))
  have hFc : ContinuousOn F (U \ ↑(T.erase (q : Fin 3 → ℝ))) := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine (f.continuous.comp (Continuous.subtype_map continuous_id fun y hy => hy.1)).congr
      fun y => hF _ y.2.1
  have hq0 : F q = 0 := by
    have h := (hT q).2 q.2
    rw [← hF q (c.zeroSet_subset h)]
    exact (c.mem_zeroSet_iff _).1 h
  have himg : singularChainPush 3 d.toMap P =
      Finsupp.single (affineSimplexOn hFc (a q q.2) (ha q q.2)) 1 := by
    rw [singularChainPush_single]
    congr 1
    exact SingularSimplex.ext_toMap fun t => by
      simp only [affineSimplexOn, SingularSimplex.toMap_ofMap]
      exact hF _ (ha q q.2 t).1
  have hbd0 : singularChainBoundary (Fin 3 → ℝ) 3
      (singularChainPush 3 d.toMap P) ∈ singularChainsIn (Fin 3 → ℝ) {0}ᶜ (3 - 1) := by
    rw [singularChainBoundary_singularChainPush]
    exact singularChainPush_mem_singularChainsIn _ d.toMap (fun y hy => d.mapsTo_toMap hy) hPbd
  rw [himg]
  rw [himg] at hbd0
  exact localDegree_affineSimplexOn hFc ((hV q q.2).1.mem_nhds (hV q q.2).2) hq0 hFa
    (hL q q.2) (hdet q q.2) _ (ha q q.2) _ (ht₀ q q.2) (h₀ q q.2) _ (hor q q.2) (hb q q.2) hbd0

end ZeroSetChart

end AlgebraicTopology
