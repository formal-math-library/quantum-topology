/-
Finite families of elements of the fundamental group are carried by framed links.
-/
import Canon.Lemmas.Skein.Homotopy.CoreClass
import Canon.Lemmas.Skein.Homotopy.Dense
import Canon.Lemmas.Skein.Homotopy.LoopCurve
import Canon.Lemmas.Skein.Fibred.Crossings
import Canon.Lemmas.Covering.SemilocallySimplyConnectedCorners
import Canon.Lemmas.FundamentalGroup.FreeLoopLocal
import Canon.Lemmas.FundamentalGroup.FreeLoopHomotopy
import Canon.Lemmas.Manifold.InteriorInfinite
import Canon.Lemmas.Manifold.InteriorPush
import Canon.Lemmas.Manifold.ModelTopology
import Canon.Skein.Cores
import Canon.FundamentalGroup.FreeLoop

/-!
# Elements of the fundamental group carried by framed links

Let `M` be a connected three-manifold, possibly with boundary.  Every element of the fundamental
group of `M` is represented by a closed curve through interior points, and the closed curves
representing it form an open set of `C(Circle, M)`.  Since the embedded smooth closed curves
missing a given system of core curves are dense among the closed curves through interior points
(`Skein.Homotopy.exists_knot_mem_of_isOpen`), every finite family of elements of the fundamental
group is carried by a system of core curves, and by a framed link whose cores represent the given
elements.

## Main results

* `Skein.Homotopy.exists_isOpen_forall_representsLoop`: the closed curves of a manifold with
  corners which represent a given element of the fundamental group form an open set.
* `Skein.Homotopy.exists_representsLoop_isInteriorPoint`: every element of the fundamental group
  of a connected manifold is represented by a closed curve through interior points.
* `Skein.Homotopy.isCoreSystem_snoc`: a knot missing a core system can be added to it.
* `Skein.Homotopy.exists_isCoreSystem_representsLoop_notMem`: realisation of a finite family by
  a core system missing a closed set, given loops in the classes which miss it.
* `Skein.Homotopy.exists_isCoreSystem_representsLoop`,
  `Skein.Homotopy.exists_hasCores_representsLoop`: realisation of finite families by core systems
  and by framed links.
-/

open Set Topology
open scoped Manifold ContDiff

noncomputable section

namespace Skein.Homotopy

open Skein.Fibred FundamentalGroup

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- **The closed curves of a manifold with corners represented by a given element of the
fundamental group form an open set** of `C(Circle, M)`. -/
theorem exists_isOpen_forall_representsLoop (I : ModelWithCorners ℝ E H) {x : M}
    {g : FundamentalGroup M x} {d : C(Circle, M)} (h : RepresentsLoop g d) :
    ∃ N : Set C(Circle, M), IsOpen N ∧ d ∈ N ∧ ∀ κ ∈ N, RepresentsLoop g κ :=
  haveI := ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners I M
  h.exists_isOpen (ChartedSpace.semilocallySimplyConnected_of_modelWithCorners I M)

/-- **Every element of the fundamental group of a connected manifold is represented by a closed
curve through interior points.** -/
theorem exists_representsLoop_isInteriorPoint [FiniteDimensional ℝ E] [T2Space M]
    [IsManifold I 1 M] [ConnectedSpace M] {x : M} (g : FundamentalGroup M x) :
    ∃ d : C(Circle, M), RepresentsLoop g d ∧ ∀ z, I.IsInteriorPoint (d z) := by
  have := ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners I M
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  -- an interior point and a path to it
  obtain ⟨x₁, hx₁⟩ : ∃ x₁ : M, I.IsInteriorPoint x₁ := (I.dense_interior (M := M)).nonempty
  let q : Path x x₁ := PathConnectedSpace.somePath x x₁
  -- a loop at the interior point in the class of `g`, pushed into the interior
  obtain ⟨p, hp⟩ := Path.Homotopic.Quotient.mk_surjective
    (toPath (fundamentalGroupMulEquivOfPath q g))
  obtain ⟨p', hpp', hp'⟩ := Manifold.exists_path_homotopic_isInteriorPoint hx₁ p
  obtain ⟨d, hd⟩ := exists_circleMap p'
  refine ⟨d, ?_, fun z => ?_⟩
  · have h1 : RepresentsLoop (fromPath (Path.Homotopic.Quotient.mk p')) d :=
      representsLoop_fromPath p' d hd
    have h2 : fromPath (Path.Homotopic.Quotient.mk p') = fundamentalGroupMulEquivOfPath q g := by
      rw [Path.Homotopic.Quotient.eq.2 hpp', hp]
    rw [h2] at h1
    exact (representsLoop_mulEquivOfPath_iff q).1 h1
  · obtain ⟨t, rfl⟩ := exists_unitInterval_exp_eq z
    rw [hd]
    exact hp' t

/-- **Adding a knot to a core system.**  If the curves `c` form a core system, the curve `k` is
a knot (a core system of one curve) and `k` does not meet the curves of `c`, then the curves of
`c` followed by `k` form a core system. -/
theorem isCoreSystem_snoc {n : ℕ} {c : Fin n → ℝ → M} (hc : IsCoreSystem I c) {k : ℝ → M}
    (hk : IsCoreSystem I fun _ : Fin 1 => k) (hkc : ∀ j s t, k t ≠ c j s) :
    IsCoreSystem I (Fin.snoc (α := fun _ => ℝ → M) c k) := by
  refine ⟨fun i => ?_, fun i => ?_, fun i => ?_, fun i j => ?_, fun i => ?_⟩
  · refine Fin.lastCases ?_ (fun i => ?_) i
    · rw [Fin.snoc_last]
      exact hk.1 0
    · rw [Fin.snoc_castSucc]
      exact hc.1 i
  · refine Fin.lastCases ?_ (fun i => ?_) i
    · rw [Fin.snoc_last]
      exact hk.2.1 0
    · rw [Fin.snoc_castSucc]
      exact hc.2.1 i
  · refine Fin.lastCases ?_ (fun i => ?_) i
    · rw [Fin.snoc_last]
      exact hk.2.2.1 0
    · rw [Fin.snoc_castSucc]
      exact hc.2.2.1 i
  · refine Fin.lastCases ?_ (fun i => ?_) i
    · refine Fin.lastCases ?_ (fun j => ?_) j
      · intro s s' h
        rw [Fin.snoc_last] at h
        exact ⟨rfl, (hk.2.2.2.1 0 0 s s' h).2⟩
      · intro s s' h
        rw [Fin.snoc_last, Fin.snoc_castSucc] at h
        exact absurd h (hkc j s' s)
    · refine Fin.lastCases ?_ (fun j => ?_) j
      · intro s s' h
        rw [Fin.snoc_last, Fin.snoc_castSucc] at h
        exact absurd h.symm (hkc i s s')
      · intro s s' h
        rw [Fin.snoc_castSucc, Fin.snoc_castSucc] at h
        obtain ⟨hij, hs⟩ := hc.2.2.2.1 i j s s' h
        exact ⟨congrArg Fin.castSucc hij, hs⟩
  · refine Fin.lastCases ?_ (fun i => ?_) i
    · rw [Fin.snoc_last]
      exact hk.2.2.2.2 0
    · rw [Fin.snoc_castSucc]
      exact hc.2.2.2.2 i

/-- **Realisation by core systems off a closed set.**  Let `Q` be a closed set of a connected
three-manifold and let `γ` be a finite family of elements of the fundamental group each of which
is represented by a closed curve through interior points missing `Q`.  Then the family is
represented by the loops of a core system missing `Q`.  The curves are chosen one at a time: the
given loop in the class has a neighbourhood of loops in that class missing `Q`
(`Skein.Homotopy.exists_isOpen_forall_representsLoop`), and this neighbourhood contains a knot
missing the curves already chosen (`Skein.Homotopy.exists_knot_mem_of_isOpen`). -/
theorem exists_isCoreSystem_representsLoop_notMem [T2Space M] [IsManifold I ∞ M]
    [ConnectedSpace M] (hE : Module.finrank ℝ E = 3) (x : M) {Q : Set M} (hQ : IsClosed Q)
    {k : ℕ} (γ : Fin k → FundamentalGroup M x)
    (hγ : ∀ i, ∃ d : C(Circle, M), RepresentsLoop (γ i) d ∧ (∀ z, I.IsInteriorPoint (d z)) ∧
      ∀ z, d z ∉ Q) :
    ∃ c : Fin k → C(Circle, M), IsCoreSystem I (fun i => loopCurve (c i)) ∧
      (∀ i, RepresentsLoop (γ i) (c i)) ∧ ∀ i z, c i z ∉ Q := by
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by rw [hE]; norm_num)
  have : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by norm_num)
  induction k with
  | zero =>
    exact ⟨fun i => i.elim0, ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
      fun i => i.elim0, fun i => i.elim0⟩, fun i => i.elim0, fun i => i.elim0⟩
  | succ k ih =>
    obtain ⟨c, hc, hcγ, hcQ⟩ := ih (fun i => γ i.castSucc) fun i => hγ i.castSucc
    -- the given loop in the class of the last element, and its neighbourhood
    obtain ⟨d, hd, hdi, hdQ⟩ := hγ (Fin.last k)
    obtain ⟨N, hN, hdN, hNg⟩ := exists_isOpen_forall_representsLoop I hd
    have hNQ : IsOpen {κ : C(Circle, M) | MapsTo κ univ Qᶜ} :=
      ContinuousMap.isOpen_setOfPred_mapsTo isCompact_univ hQ.isOpen_compl
    -- a knot near it missing the curves already chosen
    obtain ⟨k₀, κ, hk₀, hκ, ⟨hκN, hκQ⟩, hmiss⟩ :=
      exists_knot_mem_of_isOpen hE d hdi (hN.inter hNQ) ⟨hdN, fun z _ => hdQ z⟩
        (fun i => loopCurve (c i)) hc.1
    have hκk : loopCurve κ = k₀ := funext hκ
    have hmiss' : ∀ j s t, k₀ t ≠ loopCurve (c j) s := by
      intro j s t
      have h1 := hmiss j (Int.fract s) ⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩ t
      have h2 : loopCurve (c j) (Int.fract s) = loopCurve (c j) s := by
        have h3 := hc.apply_add_intCast j (Int.fract s) ⌊s⌋
        rw [Int.fract_add_floor] at h3
        exact h3.symm
      rwa [h2] at h1
    refine ⟨Fin.snoc c κ, ?_, fun i => ?_, fun i => ?_⟩
    · have h := isCoreSystem_snoc hc hk₀ hmiss'
      have e : (fun i => loopCurve ((Fin.snoc c κ : Fin (k + 1) → C(Circle, M)) i)) =
          Fin.snoc (α := fun _ => ℝ → M) (fun i => loopCurve (c i)) k₀ := by
        funext i
        refine Fin.lastCases ?_ (fun i => ?_) i
        · rw [Fin.snoc_last, Fin.snoc_last, hκk]
        · rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
      rw [e]
      exact h
    · refine Fin.lastCases ?_ (fun i => ?_) i
      · rw [Fin.snoc_last]
        exact hNg κ hκN
      · rw [Fin.snoc_castSucc]
        exact hcγ i
    · refine Fin.lastCases ?_ (fun i => ?_) i
      · rw [Fin.snoc_last]
        exact fun z => hκQ (mem_univ z)
      · rw [Fin.snoc_castSucc]
        exact hcQ i

/-- **Realisation by core systems.**  In a connected three-manifold every finite family of
elements of the fundamental group is represented by the loops of a core system. -/
theorem exists_isCoreSystem_representsLoop [T2Space M] [IsManifold I ∞ M] [ConnectedSpace M]
    (hE : Module.finrank ℝ E = 3) (x : M) {k : ℕ} (γ : Fin k → FundamentalGroup M x) :
    ∃ c : Fin k → C(Circle, M), IsCoreSystem I (fun i => loopCurve (c i)) ∧
      ∀ i, RepresentsLoop (γ i) (c i) := by
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by rw [hE]; norm_num)
  have : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by norm_num)
  obtain ⟨c, hc, hcγ, -⟩ := exists_isCoreSystem_representsLoop_notMem hE x isClosed_empty γ
    fun i => by
      obtain ⟨d, hd, hdi⟩ := exists_representsLoop_isInteriorPoint (I := I) (γ i)
      exact ⟨d, hd, hdi, fun z => notMem_empty _⟩
  exact ⟨c, hc, hcγ⟩

/-- **Realisation by framed links.**  In a connected three-manifold every finite family of
elements of the fundamental group is represented by the core curves of a framed link. -/
theorem exists_hasCores_representsLoop [T2Space M] [IsManifold I ∞ M] [ConnectedSpace M]
    (hE : Module.finrank ℝ E = 3) (x : M) {k : ℕ} (γ : Fin k → FundamentalGroup M x) :
    ∃ (L : FramedLink I M) (c : Fin k → C(Circle, M)), L.HasCores c ∧
      ∀ i, RepresentsLoop (γ i) (c i) := by
  obtain ⟨c, hc, hcγ⟩ := exists_isCoreSystem_representsLoop (I := I) hE x γ
  obtain ⟨L, b, hb, hL, hbc⟩ := exists_isFraming hE hc
  exact ⟨L, c, ⟨b, hb, hL, fun i s => (hbc i s).symm⟩, hcγ⟩

end Skein.Homotopy
