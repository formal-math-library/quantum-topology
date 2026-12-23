import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.Meridians.CutValues
import Canon.Other.Proofs.Lemmas.Manifold.Surface.BandRelation
import Canon.Other.Proofs.Lemmas.Topology.Plane.PunctureRelation

/-!
# Further circles in the planar model of a cut surface

Some of a family of disjoint bands are a cut system with a planar model. The other bands are then
bands in the punctured plane, and beyond each of them lie some of the ends. In a commutative group
of exponent two the value on the core of such a band is the product of the values on the cores at
the ends beyond it, and so are the degrees of the dual maps modulo two.

## Main definitions

* `Canon.PlanarModel.restBand`: a further band seen in the plane;
* `Canon.PlanarModel.planeCompl`: the punctured plane without their cores;
* `Canon.PlanarModel.farSides`: the sides of the cut system at the ends beyond a band.

## Main results

* `Canon.PlanarModel.isEndIn_connectedComponentIn_iff`
* `Canon.PlanarModel.map_core_eq_prod`, `Canon.PlanarModel.bandDegree_eq_sum`
-/

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff unitInterval
open Path.Homotopic (Quotient)
open Path.Homotopic.Quotient renaming mk → cls

namespace Canon

open AxisPunctures

namespace PlanarModel

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] {g n : ℕ}
  {e : Fin g → ℝ × ℝ → S}

/-- A band off the cores is a band in the plane of a model. -/
theorem isAnnularBand_invFun (M : PlanarModel e n) (hopen : IsOpen (coreCompl e))
    {b : ℝ × ℝ → S} (hb : IsAnnularBand (𝓡 2) b) (h : range b ⊆ coreCompl e) :
    IsAnnularBand 𝓘(ℝ, ℂ) fun q => M.invFun (b q) := by
  have hfb : ∀ q, ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ (fun q => M.invFun (b q)) q := fun q =>
    (M.contMDiffOn_invFun.contMDiffAt (hopen.mem_nhds (h ⟨q, rfl⟩))).comp q
      hb.contMDiff.contMDiffAt
  have hback : ∀ q, M.toFun (M.invFun (b q)) = b q := fun q => M.rightInvOn (h ⟨q, rfl⟩)
  refine ⟨hfb, fun x s => congrArg M.invFun (hb.periodic x s),
    fun p q hpq => hb.injective_mod p q (by rw [← hback p, ← hback q]; exact congrArg M.toFun hpq),
    fun q => ?_⟩
  have hga : ContMDiffAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ M.toFun (M.invFun (b q)) :=
    M.contMDiffOn_toFun.contMDiffAt
      (isOpen_complement.mem_nhds (M.mapsTo_invFun (h ⟨q, rfl⟩)))
  have hcomp := mfderiv_comp q (hga.mdifferentiableAt (by simp))
    ((hfb q).mdifferentiableAt (by simp))
  rw [show (M.toFun ∘ fun q => M.invFun (b q)) = b from funext hback] at hcomp
  have hinj : Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) (fun q => M.invFun (b q)) q) :=
    Injective.of_comp (f := mfderiv 𝓘(ℝ, ℂ) (𝓡 2) M.toFun (M.invFun (b q))) (by
      rw [← ContinuousLinearMap.coe_comp, ← hcomp]
      exact (hb.bijective_mfderiv q).1)
  let L : ℝ × ℝ →ₗ[ℝ] ℂ :=
    (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) (fun q => M.invFun (b q)) q).toLinearMap
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := L)
    (by simp [Complex.finrank_real_complex])).1 hinj⟩

/-- The chart carries a component of a set of the plane to the component of its image. -/
theorem mem_connectedComponentIn_iff (M : PlanarModel e n) {U : Set ℂ} {V : Set S}
    (hU : U ⊆ complement n) (hV : V ⊆ coreCompl e) (hUV : MapsTo M.toFun U V)
    (hVU : MapsTo M.invFun V U) {x y : S} (hx : x ∈ V) (hy : y ∈ V) :
    x ∈ connectedComponentIn V y ↔ M.invFun x ∈ connectedComponentIn U (M.invFun y) := by
  refine ⟨fun h => (isPreconnected_connectedComponentIn.image _
    ((M.contMDiffOn_invFun.continuousOn.mono hV).mono
      (connectedComponentIn_subset _ _))).subset_connectedComponentIn
    ⟨y, mem_connectedComponentIn hy, rfl⟩
    ((image_mono (connectedComponentIn_subset _ _)).trans hVU.image_subset) ⟨x, h, rfl⟩,
    fun h => ?_⟩
  rw [← M.rightInvOn (hV hx), ← M.rightInvOn (hV hy)]
  exact (isPreconnected_connectedComponentIn.image _
    ((M.contMDiffOn_toFun.continuousOn.mono hU).mono
      (connectedComponentIn_subset _ _))).subset_connectedComponentIn
    ⟨_, mem_connectedComponentIn (hVU hy), rfl⟩
    ((image_mono (connectedComponentIn_subset _ _)).trans hUV.image_subset) ⟨_, h, rfl⟩

/-- The chart takes a small circle at an end onto the side of the band there. -/
theorem toFun_endPoint_eq (M : PlanarModel e n) (k : Fin g × Bool) {r : ℝ} (hr : 0 < r)
    (hr' : r < M.radius) (t : ℝ) :
    M.toFun (endPoint (M.endEquiv k) r t) = e k.1 ((M.sign k : ℤ) * t, coreSide k.2 * r) := by
  have h := M.toFun_endPoint k r ((M.sign k : ℤ) * t) hr hr'
  rwa [← mul_assoc, show ((M.sign k : ℤ) : ℝ) * ((M.sign k : ℤ) : ℝ) = 1 by
    rcases Int.units_eq_one_or (M.sign k) with h | h <;> simp [h], one_mul] at h

/-- Seen in the plane a side of a band of the cut system is round its end. -/
theorem endPoint_eq_invFun (M : PlanarModel e n) (k : Fin g × Bool) {r : ℝ} (hr : 0 < r)
    (hr' : r < M.radius) (t : ℝ) :
    endPoint (M.endEquiv k) r t = M.invFun (e k.1 ((M.sign k : ℤ) * t, coreSide k.2 * r)) := by
  rw [← M.toFun_endPoint_eq k hr hr',
    M.leftInvOn (endPoint_mem_complement _ hr (M.radius_mul_le hr') t)]

/-- An end is in a component if the side of the band at it is. -/
theorem isEndIn_connectedComponentIn_iff (M : PlanarModel e n)
    (he : ∀ i, IsAnnularBand (𝓡 2) (e i))
    (hd : Pairwise (Disjoint on fun i => range (e i))) {U : Set ℂ} {y : ℂ} (k : Fin g × Bool)
    (hU : ∀ q : ℝ × ℝ, 0 < coreSide k.2 * q.2 → M.invFun (e k.1 q) ∈ U) :
    IsEndIn (connectedComponentIn U y) (M.endEquiv k) ↔
      M.invFun (e k.1 (0, coreSide k.2)) ∈ connectedComponentIn U y := by
  set H := M.invFun '' (e k.1 '' {q | 0 < coreSide k.2 * q.2})
  have hH : IsPreconnected H := (side_subset_coreCompl he hd k.1 k.2).2.image _
    (M.contMDiffOn_invFun.continuousOn.mono (side_subset_coreCompl he hd k.1 k.2).1)
  have hHU : H ⊆ U := by
    rintro _ ⟨_, ⟨q, hq, rfl⟩, rfl⟩
    exact hU q hq
  have hmem : ∀ q : ℝ × ℝ, 0 < coreSide k.2 * q.2 → M.invFun (e k.1 q) ∈ H :=
    fun q hq => ⟨_, ⟨q, hq, rfl⟩, rfl⟩
  have h1 : 0 < coreSide k.2 * ((0 : ℝ), coreSide k.2).2 := by simp [coreSide_mul_self]
  have hstep : ∀ {a b : ℂ}, a ∈ H → b ∈ H → a ∈ connectedComponentIn U y →
      b ∈ connectedComponentIn U y := fun {a b} ha hb h => by
    rw [connectedComponentIn_eq h]
    exact hH.subset_connectedComponentIn ha hHU hb
  have hcs : ∀ {r : ℝ}, 0 < r → 0 < coreSide k.2 * (coreSide k.2 * r) := fun hr => by
    rwa [← mul_assoc, coreSide_mul_self, one_mul]
  refine ⟨fun ⟨r, hr, hY⟩ => ?_, fun h => ⟨M.radius / 2, half_pos M.radius_pos,
    fun r hr t => ?_⟩⟩
  · have hmin : 0 < min r (M.radius / 2) := lt_min hr (half_pos M.radius_pos)
    have := hY _ ⟨hmin, min_le_left _ _⟩ 0
    rw [M.endPoint_eq_invFun k hmin ((min_le_right _ _).trans_lt (half_lt_self M.radius_pos))]
      at this
    exact hstep (hmem _ (hcs hmin)) (hmem _ h1) this
  · rw [M.endPoint_eq_invFun k hr.1 (hr.2.trans_lt (half_lt_self M.radius_pos))]
    exact hstep (hmem _ h1) (hmem _ (hcs hr.1)) h

variable {ι : Type*} {b : ι → ℝ × ℝ → S} {u : Fin g → ι}

/-- A band that is not of the cut system, seen in the plane. -/
def restBand (M : PlanarModel (fun k => b (u k)) n) (c : {c // c ∉ range u}) (q : ℝ × ℝ) : ℂ :=
  M.invFun (b c q)

/-- The punctured plane without the cores of the bands that are not of the cut system. -/
def planeCompl (M : PlanarModel (fun k => b (u k)) n) : Set ℂ :=
  complement n ∩ coreCompl M.restBand

variable (M : PlanarModel (fun k => b (u k)) n)

omit [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] in
theorem range_subset_coreCompl (hd : Pairwise (Disjoint on fun c => range (b c)))
    (c : {c // c ∉ range u}) : range (b c) ⊆ coreCompl fun k => b (u k) := by
  rintro _ ⟨q, rfl⟩ k t h
  exact disjoint_left.1 (hd fun hh : u k = c.1 => c.2 ⟨k, hh⟩) ⟨_, h⟩ (mem_range_self q)

theorem range_restBand_subset (hd : Pairwise (Disjoint on fun c => range (b c)))
    (c : {c // c ∉ range u}) : range (M.restBand c) ⊆ complement n := by
  rintro _ ⟨q, rfl⟩
  exact M.mapsTo_invFun (range_subset_coreCompl hd c (mem_range_self q))

theorem isAnnularBand_restBand [IsManifold (𝓡 2) ∞ S] [T2Space S]
    (hb : ∀ c, IsAnnularBand (𝓡 2) (b c))
    (hd : Pairwise (Disjoint on fun c => range (b c))) (c : {c // c ∉ range u}) :
    IsAnnularBand 𝓘(ℝ, ℂ) (M.restBand c) :=
  M.isAnnularBand_invFun (isOpen_coreCompl fun k => hb (u k)) (hb c)
    (range_subset_coreCompl hd c)

theorem toFun_restBand (hd : Pairwise (Disjoint on fun c => range (b c)))
    (c : {c // c ∉ range u}) (q : ℝ × ℝ) : M.toFun (M.restBand c q) = b c q :=
  M.rightInvOn (range_subset_coreCompl hd c (mem_range_self q))

theorem disjoint_restBand (hd : Pairwise (Disjoint on fun c => range (b c))) :
    Pairwise (Disjoint on fun c => range (M.restBand c)) := by
  intro c c' hcc
  refine disjoint_left.2 fun z ⟨q, hq⟩ ⟨q', hq'⟩ => ?_
  have h := congrArg M.toFun (hq.trans hq'.symm)
  rw [M.toFun_restBand hd, M.toFun_restBand hd] at h
  exact disjoint_left.1 (hd fun hh : c.1 = c'.1 => hcc (Subtype.ext hh)) (mem_range_self q)
    ⟨q', h.symm⟩

omit [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] in
theorem coreCompl_subset_coreCompl_comp : coreCompl b ⊆ coreCompl fun k => b (u k) :=
  fun _ h _ => h _

theorem mapsTo_planeCompl :
    MapsTo M.toFun M.planeCompl (coreCompl b) := by
  rintro z ⟨hz, hzc⟩ c t h
  by_cases hc : c ∈ range u
  · obtain ⟨k, rfl⟩ := hc
    exact M.mapsTo_toFun hz k t h
  · refine hzc ⟨c, hc⟩ t ?_
    change M.invFun (b c (t, 0)) = z
    rw [h, M.leftInvOn hz]

theorem mapsTo_coreCompl (hd : Pairwise (Disjoint on fun c => range (b c))) :
    MapsTo M.invFun (coreCompl b) M.planeCompl := fun x hx =>
  ⟨M.mapsTo_invFun (coreCompl_subset_coreCompl_comp hx), fun c t h => hx c t <| by
    have h' := congrArg M.toFun h
    rwa [M.toFun_restBand hd, M.rightInvOn (coreCompl_subset_coreCompl_comp hx)] at h'⟩

/-- The sides of the cut system at the ends beyond a further band, seen from one of its sides. -/
def farSides (c : {c // c ∉ range u}) (s : Bool) : Finset (Fin g × Bool) :=
  open Classical in Finset.univ.filter fun k => M.endEquiv k ∈ farEnds n (M.restBand c) s

theorem mem_farSides {c : {c // c ∉ range u}} {s : Bool} {k : Fin g × Bool} :
    k ∈ M.farSides c s ↔ M.endEquiv k ∈ farEnds n (M.restBand c) s := by
  simp [farSides]

end PlanarModel

namespace PlanarModel

variable {S : ClosedOrientedManifold 2} {g n : ℕ} {ι : Type*} {b : ι → ℝ × ℝ → S.carrier}
  {u : Fin g → ι} (M : PlanarModel (fun k => b (u k)) n)

/-- A class of the core of a further band, seen in the plane, is one of the core on the surface. -/
theorem isLoopClass_map_edgeLoop (hb : ∀ c, IsAnnularBand (𝓡 2) (b c))
    (hd : Pairwise (Disjoint on fun c => range (b c))) (c : {c // c ∉ range u}) {v : ℝ}
    {z : FundamentalGroup (complement n) (base n)}
    (hz : IsLoopClass z (cls (edgeLoop (M.isAnnularBand_restBand hb hd c) v fun t =>
      M.range_restBand_subset hd c (mem_range_self (t, v))))) :
    IsLoopClass (M.hom z) (cls (bandEdge (hb c) 0)) :=
  IsLoopClass.bandEdge_height (hb c)
    ((hz.map M.chart).congr (γ' := bandEdge (hb c) v)
      (.inl fun t => (M.toFun_restBand hd c ((t : ℝ), v)).symm)) 0

/-- In a commutative group of exponent two the value on the core of a further band is the product
of the values on the cores at the ends beyond it. -/
theorem map_core_eq_prod [ConnectedSpace S.carrier] (hb : ∀ c, IsAnnularBand (𝓡 2) (b c))
    (hd : Pairwise (Disjoint on fun c => range (b c)))
    (hc : IsConnected (coreCompl fun k => b (u k))) {x : S.carrier} {A : Type*} [CommGroup A]
    (hA : ∀ a : A, a * a = 1) (ψ : FundamentalGroup S.carrier x →* A)
    {a : ι → FundamentalGroup S.carrier x}
    (ha : ∀ c, IsLoopClass (a c) (cls (bandEdge (hb c) 0))) (c : {c // c ∉ range u}) (s : Bool) :
    ψ (a c) = ∏ k ∈ M.farSides c s, ψ (a (u k.1)) := by
  classical
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) S.carrier
  have : PathConnectedSpace S.carrier := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have := M.pathConnectedSpace_complement hc
  let f := FundamentalGroup.fundamentalGroupMulEquivOfPath
    (PathConnectedSpace.somePath (M.chart (base n)) x)
  let φ := (ψ.comp f.toMonoidHom).comp M.hom
  have hB := M.isAnnularBand_restBand hb hd c
  have hn := M.range_restBand_subset hd c
  obtain ⟨z, hz⟩ := exists_isLoopClass (base n)
    (cls (edgeLoop hB 0 fun t => hn (mem_range_self (t, (0 : ℝ)))))
  have h1 : φ z = ψ (a c) := ((M.isLoopClass_map_edgeLoop hb hd c hz).base _).hom_eq hA (ha c) ψ
  have h2 : ∀ k, φ (endWord (M.endEquiv k)) = ψ (a (u k.1)) := fun k =>
    ((M.isLoopClass_endWord (fun i => hb (u i)) hc k).base _).hom_eq hA (ha _) ψ
  rw [← h1, map_eq_prod_farEnds hB hn s hA φ
    (L := (M.farSides c s).map M.endEquiv.toEmbedding) (fun l => by simp [mem_farSides]) hz,
    Finset.prod_map]
  exact Finset.prod_congr rfl fun k _ => h2 k

/-- Modulo two the degree of the dual map of a further band is the sum of those of the bands at
the ends beyond it. -/
theorem bandDegree_eq_sum (hb : ∀ c, IsAnnularBand (𝓡 2) (b c))
    (hd : Pairwise (Disjoint on fun c => range (b c))) (hu : Injective u)
    (c : {c // c ∉ range u}) (s : Bool) (x : S.carrier) (a : FundamentalGroup S.carrier x) :
    (bandDegree (hb c) x a : ZMod 2) =
      ∑ k ∈ M.farSides c s, (bandDegree (hb (u k.1)) x a : ZMod 2) := by
  classical
  let e' : Option (Fin g) → ℝ × ℝ → S.carrier := fun o => b (o.elim c.1 u)
  have he' : ∀ o, IsAnnularBand (𝓡 2) (e' o) := fun o => hb _
  have hd' : Pairwise (Disjoint on fun o => range (e' o)) := fun o o' hoo => hd fun h => hoo (by
    cases o <;> cases o' <;> simp only [Option.elim] at h
    · rfl
    · exact absurd ⟨_, h.symm⟩ c.2
    · exact absurd ⟨_, h⟩ c.2
    · exact congrArg some (hu h))
  set V := complement n \ range fun t => M.restBand c (t, 0)
  have hB := M.isAnnularBand_restBand hb hd c
  have hn := M.range_restBand_subset hd c
  have hsub : coreCompl e' ⊆ coreCompl fun k => b (u k) := fun _ h k => h (some k)
  have hinv : MapsTo M.invFun (coreCompl e') V := fun y hy => ⟨M.mapsTo_invFun (hsub hy),
    fun ⟨t, ht⟩ => hy none t (by
      have h := congrArg M.toFun ht
      rwa [M.toFun_restBand hd, M.rightInvOn (hsub hy)] at h)⟩
  have hto : MapsTo M.toFun V (coreCompl e') := by
    rintro z ⟨hz, hzc⟩ (_ | k) t h
    · refine hzc ⟨t, ?_⟩
      change M.invFun (b c (t, 0)) = z
      rw [show b c (t, 0) = M.toFun z from h, M.leftInvOn hz]
    · exact M.mapsTo_toFun hz k t h
  set W := connectedComponentIn (coreCompl e') (b c (0, coreSide (!s)))
  have hcside : ∀ v : Bool, b c (0, coreSide v) ∈ coreCompl e' := fun v =>
    apply_mem_coreCompl he' hd' none (coreSide_ne_zero v)
  have hW : ∀ (o : Option (Fin g)) (v : Bool), e' o (0, coreSide v) ∈ W ↔
      M.invFun (e' o (0, coreSide v)) ∈ connectedComponentIn V (M.restBand c (0, coreSide (!s))) :=
    fun o v => M.mem_connectedComponentIn_iff sdiff_subset hsub hto hinv
      (apply_mem_coreCompl he' hd' o (coreSide_ne_zero v)) (hcside _)
  have hWk : ∀ k : Fin g × Bool, b (u k.1) (0, coreSide k.2) ∈ W ↔ k ∈ M.farSides c s := fun k => by
    rw [mem_farSides]
    refine (hW (some k.1) k.2).trans (M.isEndIn_connectedComponentIn_iff (fun i => hb (u i))
      (fun i j h => hd (hu.ne h)) k fun q hq => ?_).symm
    exact hinv (apply_mem_coreCompl he' hd' (some k.1) (right_ne_zero_of_mul hq.ne'))
  have hWc : b c (0, coreSide (!s)) ∈ W ∧ b c (0, coreSide s) ∉ W :=
    ⟨mem_connectedComponentIn (hcside _), fun h => by
      have h' := (hW none s).1 h
      rw [connectedComponentIn_side hB hn] at h'
      exact disjoint_left.1 (disjoint_sideRegion hB s)
        (mem_connectedComponentIn (apply_notMem_core hB 0 (coreSide_ne_zero s))) h'.1⟩
  have key := congrArg (Int.cast : ℤ → ZMod 2) 
    (sum_degree_sides_eq_zero he' hd' (b c (0, coreSide (!s))) x a)
  simp only [Int.cast_sum, Int.cast_mul, Int.cast_sub, Int.cast_add, Int.cast_zero,
    Fintype.sum_option] at key
  have hneg : ∀ y : ZMod 2, -y = y := by decide
  simp only [sub_eq_add_neg, hneg] at key
  rw [show connectedComponentIn (coreCompl e') (b c (0, coreSide (!s))) = W from rfl] at key
  have hcs : ((W.indicator (fun _ => (1 : ℤ)) (e' none (0, 1)) : ℤ) : ZMod 2) +
      ((W.indicator (fun _ => (1 : ℤ)) (e' none (0, -1)) : ℤ) : ZMod 2) = 1 := by
    cases s <;>
      simp only [coreSide, Bool.not_false, Bool.not_true, cond_true, cond_false] at hWc <;>
      simp [e', hWc.1, hWc.2]
  rw [hcs, one_mul, add_eq_zero_iff_eq_neg, hneg] at key
  refine key.trans ?_
  have hind : ∀ k : Fin g × Bool, ((W.indicator (fun _ => (1 : ℤ))
      (b (u k.1) (0, coreSide k.2)) : ℤ) : ZMod 2) = if k ∈ M.farSides c s then 1 else 0 :=
    fun k => by simp [indicator_apply, hWk]
  rw [← Finset.sum_ite_mem_eq (M.farSides c s), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ => ?_
  have ht := hind (k, true)
  have hf := hind (k, false)
  simp only [coreSide, cond_true, cond_false] at ht hf
  rw [Fintype.sum_bool]
  simp only [e', Option.elim_some]
  rw [ht, hf, add_mul, boole_mul, boole_mul]

/-- The chart of the punctured plane without the further cores in the complement of all cores. -/
def pieceMap :
    C(M.planeCompl, coreCompl b) :=
  ⟨fun z => ⟨M.toFun z, M.mapsTo_planeCompl z.2⟩,
    (M.contMDiffOn_toFun.continuousOn.comp_continuous continuous_subtype_val
      fun z => z.2.1).subtype_mk _⟩

/-- The sides of the cut system at the ends beyond a side: a side of the cut system is at its own
end. -/
def sideEnds (c : ι) (s : Bool) : Finset (Fin g × Bool) :=
  open Classical in
  if h : c ∈ range u then Finset.univ.filter fun k => u k.1 = c ∧ k.2 = s
  else M.farSides ⟨c, h⟩ s

theorem sideEnds_apply (hu : Injective u) (k : Fin g × Bool) :
    M.sideEnds (u k.1) k.2 = {k} := by
  classical
  ext k'
  simp [sideEnds, hu.eq_iff, Prod.ext_iff]

theorem sideEnds_of_notMem {c : ι} (h : c ∉ range u) (s : Bool) :
    M.sideEnds c s = M.farSides ⟨c, h⟩ s := by
  simp [sideEnds, h]

/-- Different sides of one component have different ends beyond them. -/
theorem disjoint_sideEnds (hb : ∀ c, IsAnnularBand (𝓡 2) (b c))
    (hd : Pairwise (Disjoint on fun c => range (b c))) (hu : Injective u) {y : ℂ} {c c' : ι}
    {s s' : Bool} (hne : (c, s) ≠ (c', s'))
    (h : M.invFun (b c (0, coreSide s)) ∈ connectedComponentIn M.planeCompl y)
    (h' : M.invFun (b c' (0, coreSide s')) ∈ connectedComponentIn M.planeCompl y) :
    Disjoint (M.sideEnds c s) (M.sideEnds c' s') := by
  classical
  have hB := M.isAnnularBand_restBand hb hd
  have hn := M.range_restBand_subset hd
  have hend : ∀ {k : Fin g × Bool},
      M.invFun (b (u k.1) (0, coreSide k.2)) ∈ connectedComponentIn M.planeCompl y →
        IsEndIn (connectedComponentIn M.planeCompl y) (M.endEquiv k) := fun {k} hk =>
    (M.isEndIn_connectedComponentIn_iff (fun i => hb (u i)) (fun i j hij => hd (hu.ne hij)) k
      fun q hq => M.mapsTo_coreCompl hd
        (apply_mem_coreCompl hb hd _ (right_ne_zero_of_mul hq.ne'))).2 hk
  refine Finset.disjoint_left.2 fun k hk hk' => ?_
  by_cases hc : c ∈ range u <;> by_cases hc' : c' ∈ range u
  · simp only [sideEnds, dif_pos hc, dif_pos hc', Finset.mem_filter] at hk hk'
    exact hne (Prod.ext (hk.2.1.symm.trans hk'.2.1) (hk.2.2.symm.trans hk'.2.2))
  · simp only [sideEnds, dif_pos hc, Finset.mem_filter] at hk
    obtain ⟨-, rfl, rfl⟩ := hk
    rw [sideEnds_of_notMem M hc', mem_farSides] at hk'
    exact notMem_farEnds_of_isEndIn (j := ⟨c', hc'⟩) hB hn h' (hend h) hk'
  · simp only [sideEnds, dif_pos hc', Finset.mem_filter] at hk'
    obtain ⟨-, rfl, rfl⟩ := hk'
    rw [sideEnds_of_notMem M hc, mem_farSides] at hk
    exact notMem_farEnds_of_isEndIn (j := ⟨c, hc⟩) hB hn h (hend h') hk
  · rw [sideEnds_of_notMem M hc, mem_farSides] at hk
    rw [sideEnds_of_notMem M hc', mem_farSides] at hk'
    exact disjoint_left.1 (disjoint_farEnds (k := (⟨c, hc⟩, s)) (k' := (⟨c', hc'⟩, s')) hB
      (M.disjoint_restBand hd) hn (fun e => hne (by simpa using e)) h h') hk hk'

/-- In a commutative group of exponent two the value on a core is the product of the values on
the cores at the ends beyond one of its sides. -/
theorem map_core_eq_prod_sideEnds [ConnectedSpace S.carrier]
    (hb : ∀ c, IsAnnularBand (𝓡 2) (b c)) (hd : Pairwise (Disjoint on fun c => range (b c)))
    (hu : Injective u) (hc : IsConnected (coreCompl fun k => b (u k))) {x : S.carrier} {A : Type*}
    [CommGroup A] (hA : ∀ a : A, a * a = 1) (ψ : FundamentalGroup S.carrier x →* A)
    {a : ι → FundamentalGroup S.carrier x}
    (ha : ∀ c, IsLoopClass (a c) (cls (bandEdge (hb c) 0))) (c : ι) (s : Bool) :
    ψ (a c) = ∏ k ∈ M.sideEnds c s, ψ (a (u k.1)) := by
  by_cases h : c ∈ range u
  · obtain ⟨k, rfl⟩ := h
    rw [M.sideEnds_apply hu (k, s), Finset.prod_singleton]
  · rw [M.sideEnds_of_notMem h]
    exact M.map_core_eq_prod hb hd hc hA ψ ha ⟨c, h⟩ s

/-- Modulo two the degree of a dual map is the sum of those at the ends beyond a side. -/
theorem bandDegree_eq_sum_sideEnds (hb : ∀ c, IsAnnularBand (𝓡 2) (b c))
    (hd : Pairwise (Disjoint on fun c => range (b c))) (hu : Injective u) (c : ι) (s : Bool)
    (x : S.carrier) (a : FundamentalGroup S.carrier x) :
    (bandDegree (hb c) x a : ZMod 2) =
      ∑ k ∈ M.sideEnds c s, (bandDegree (hb (u k.1)) x a : ZMod 2) := by
  by_cases h : c ∈ range u
  · obtain ⟨k, rfl⟩ := h
    rw [M.sideEnds_apply hu (k, s), Finset.sum_singleton]
  · rw [M.sideEnds_of_notMem h]
    exact M.bandDegree_eq_sum hb hd hu ⟨c, h⟩ s x a

end PlanarModel

end Canon
