/-
Triangle maps in the hat flavour for all paths near given ones over nearby marked surfaces.
-/
import Canon.Lemmas.RefinedNotions.OpenBookClass.Proofs.LowTriangles
import Canon.Lemmas.RefinedNotions.SignedNaturality.HatCounts.Proofs.EvenCounts
import Canon.Lemmas.RefinedNotions.SignedNaturality.Persistence.Proofs.NearbyDiscs
import Canon.Lemmas.FurtherProofs.FloerNaturality.CornerMaps.Proofs.SideMaps

/-!
# Triangle maps near given paths

In the hat flavour the triangle maps of a change of the upper circles count triangles that avoid the
basepoint.  So for all paths near two given regular ones, over all marked surfaces near a given one,
there is one triangle map.

## Main result

* `RefinedNotions.OpenBookClass.exists_nhds_isUpperRule`: the map.
-/

open scoped Manifold Topology ENNReal
open Set Function Filter HeegaardFloer HeegaardFloer.ModuliTransport FloerAnalysis
open FurtherTheory.FloerNaturality FurtherProofs.FloerNaturality
open FurtherTheory.FloerNaturality.Associativity (triangles triangles_of_neg)
open FloerTheory.TriangleEdges (cornerSum)
open RefinedNotions.SignedNaturality (absoluteRule ClassCharacter intCast_discs)

noncomputable section

namespace RefinedNotions.OpenBookClass

variable {N : ℕ} {M : MultiDiagram N} {i j l : Fin N} {Δ : MultiAnalyticData M}
  {c : ℝ → MarkedSurface M.Surface} [Fact (1 ≤ (3 : ℝ≥0∞))] {m : Fin M.k}
  {S : ∀ a b : Fin N, Set (M.Generator a b)} {hjl : j ≠ l}

/-- **One triangle map near two regular paths**, over all marked surfaces near the time zero. -/
theorem exists_nhds_isUpperRule (F : NearbyMulti Δ c) (hc : IsSurfaceFamily univ fun t => (c t).map)
    (H : IsTopCorner M m .hat S i hjl) (hij : i ≠ j) (hil : i ≠ l) {P₀ R₀ : MarkedPath (c 0)}
    (hP₀ : IsLowPath (markedMultiData (c 0) Δ) 3 hij (markedPoint M (c 0) i j '' S i j) P₀)
    (hR₀ : IsLowPath (markedMultiData (c 0) Δ) 3 hil (markedPoint M (c 0) i l '' S i l) R₀) :
    ∃ φ, ∃ O ∈ 𝓝 P₀, ∃ O' ∈ 𝓝 R₀, ∀ᶠ a in 𝓝 0, ∀ P R : MarkedPath (c (F.time a)),
      IsNearlySymmetricPathFor SymmetricProductSpace.mk
        (markedMultiData (c (F.time a)) Δ).nearDiagonal
        (markedMultiData (c (F.time a)) Δ).metric P →
      IsNearlySymmetricPathFor SymmetricProductSpace.mk
        (markedMultiData (c (F.time a)) Δ).nearDiagonal
        (markedMultiData (c (F.time a)) Δ).metric R →
      pullbackPath (F.map a) P ∈ O → pullbackPath (F.map a) R ∈ O' →
      IsUpperRule (i := i) hjl m .hat S (c (F.time a)) Δ P R φ := by
  have hp : (2 : ℝ≥0∞) < 3 := by norm_num
  have hp' : (3 : ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top
  obtain ⟨Q, hQ⟩ := exists_regularPath (markedMultiData (c 0) Δ) hjl
  obtain ⟨θ₀, hθ₀⟩ := H.top (c 0) Δ Q hQ
  obtain ⟨θ, rfl⟩ := (bijective_relabel (markedPoint M (c 0) j l)).2 θ₀
  obtain ⟨L, K₀, rfl, rfl, rfl, hK₀⟩ :=
    exists_isRegularFamily_of_isPath hij hjl hil hP₀.path hQ.path hR₀.path
  have G := H.product (c 0)
  have h₁ := isLowPath_of_isRegularPath hQ (torsionGenerators (markedMulti M (c 0)) m j l)
  have e := image_markedPoint_torsionGenerators m hjl (c 0)
  obtain ⟨O₀, hO₀, O₁, hO₁, O₂, hO₂, h⟩ := exists_nhds_triangles_le F hij hjl hil hp hp' G.one
    hP₀.path h₁.path hR₀.path (hP₀.hasPositiveIndexOn hp hp' G.fst.closed)
    (e ▸ h₁.hasPositiveIndexOn hp hp' G.snd.closed) (hR₀.hasPositiveIndexOn hp hp' G.top.closed)
    (e ▸ G.triangles) 0 hK₀
  refine ⟨levelMap (fun (x : S i j) (v : S i l) => cornerSum (fun x y v =>
    triangles (D := markedMulti M (c 0)) m K₀ (markedPoint M (c 0) i j x)
      (markedPoint M (c 0) j l y) (markedPoint M (c 0) i l v)) θ x.1 v.1) Flavour.hat.levels,
    O₀, hO₀, O₂, hO₂, ?_⟩
  filter_upwards [h, F.eventually_exists_isMarkedTop hp hp' G.one hc H.order h₁ hO₁]
    with a ha ⟨P', hP', htop, hPO'⟩ P R hP hR hPO hRO
  obtain ⟨L', rfl, rfl, rfl⟩ :=
    exists_trianglePaths_eq (D := markedMulti M (c (F.time a))) hij hjl P P' R
  obtain ⟨K, hK, heq⟩ := ha L' hP hP'.path hR hPO hPO' hRO
  have h := isUpperMap_rightProduct (D := markedMulti M (c (F.time a))) (m := m) (f := .hat) hij
    hjl hK (S₁ := markedPoint M _ i j '' S i j) (S₃ := markedPoint M _ i l '' S i l)
    (θ := relabel (ZMod 2) _ (markedPoint M _ j l) θ) (htop θ hθ₀) hP'
  refine ⟨_, h, ?_⟩
  rw [FlavourLevels.levelMap_hat_congr (b := fun (x : S i j) (v : S i l) n => _) fun x v => ?_]
  · exact isReadOn_levelMap fun _ _ _ => rfl
  symm
  refine (Finsupp.sum_mapDomain_index (fun _ => zero_mul _) fun _ _ _ => add_mul _ _ _).trans
    (Finsupp.sum_congr fun y hy => congrArg (_ * ·) ?_)
  exact heq m x.1 x.2 y.1 (mem_torsionGenerators_of_isMarkedTop hjl hθ₀ hy) v.1 v.2 _
    ((zero_add (y.2 : ℤ)).trans_le y.2.2)

/-- The numbers of discs that avoid the basepoint are the signed numbers modulo two. -/
theorem markedCount_zero_eq (hij : i ≠ j) (hk : M.k = 1) {S : Set (M.Generator i j)}
    (hS : FlavourLevels.HasDomainAntichain (M.pair i j hij) S) {Z : MarkedSurface M.Surface}
    {P : MarkedPath Z} (hP : (markedMultiData Z Δ).IsRegularPath 3 i j hij P) (m : Fin M.k)
    (x y : S) : markedCount (D := M.pair i j hij) m S Z P x y 0 =
      (((absoluteRule _ _).twist (1 : ClassCharacter Z.Carrier M.d)).discs (D := markedMulti M Z) m
        P (markedPoint M Z i j x) (markedPoint M Z i j y) : ZMod 2) := by
  have : Finite ((markedMulti M Z).Generator i j) :=
    ((markedMulti M Z).pair i j hij).finite_generator
  have : Subsingleton (Fin (markedMulti M Z).k) := by
    show Subsingleton (Fin M.k)
    rw [hk]
    infer_instance
  refine (MinusTriangle.levelCount_zero (markedMulti M Z).w m P _ _).symm.trans
    (intCast_discs (D := markedMulti M Z) hk 1 hP
      (FurtherProofs.ContactClass.hasDomainAntichain_marked (D := M.pair i j hij) Z hS)
      (mem_image_of_mem _ x.2) (mem_image_of_mem _ y.2)).symm

/-- **Discs that avoid the basepoint persist** for all regular paths near a given one. -/
theorem exists_nhds_markedCount (F : NearbyMulti Δ c) (hij : i ≠ j) (hk : M.k = 1)
    {S : Set (M.Generator i j)} (hS : IsDiscSetting (M.pair i j hij) .hat S) {P₀ : MarkedPath (c 0)}
    (hP₀ : (markedMultiData (c 0) Δ).IsRegularPath 3 i j hij P₀) (m : Fin M.k) :
    ∃ O ∈ 𝓝 P₀, ∀ᶠ a in 𝓝 0, ∀ P : MarkedPath (c (F.time a)),
      (markedMultiData (c (F.time a)) Δ).IsRegularPath 3 i j hij P → pullbackPath (F.map a) P ∈ O →
      ∀ x y : S, markedCount (D := M.pair i j hij) m S (c (F.time a)) P x y 0 =
        markedCount (D := M.pair i j hij) m S (c 0) P₀ x y 0 := by
  obtain ⟨O, hO, h⟩ := F.exists_nhds_signed_discs hij hk (by norm_num) ENNReal.ofNat_ne_top hP₀.path
    (fun x hx y h => (hS.closed x y h).1 hx) hS.antichain
    (isLowPath_of_isRegularPath hP₀ _).low
  refine ⟨O, hO, ?_⟩
  filter_upwards [h] with a h P hP hPO x y
  rw [markedCount_zero_eq hij hk hS.antichain hP, markedCount_zero_eq hij hk hS.antichain hP₀]
  exact congrArg _ (h P hP.path hPO 1 1 x x.2 y y.2 (fun _ => rfl) m)

/-- **Regular paths with one complex and one triangle map.**  Near each path of the data there is,
over all marked surfaces near the time zero, a regular path such that neither the numbers of discs
that avoid the basepoint nor the triangle map to a continuous curve of regular paths change. -/
theorem exists_eventually_isUpperRule (F : NearbyMulti Δ c)
    (hc : IsSurfaceFamily univ fun t => (c t).map) (H : IsTopCorner M m .hat S i hjl) (hij : i ≠ j)
    (hil : i ≠ l) (hS : IsDiscSetting (M.pair i j hij) .hat (S i j)) {P₀ : MarkedPath (c 0)}
    (hP₀ : IsNearlySymmetricPathFor SymmetricProductSpace.mk (markedMultiData (c 0) Δ).nearDiagonal
      (markedMultiData (c 0) Δ).metric P₀) {O : Set (MarkedPath (c 0))} (hO : O ∈ 𝓝 P₀)
    {q : ∀ t, LowPath (D := M.pair i l hil) (Δ.pairData i l hil) 3 (S i l) (c t)}
    (hq : IsContinuousCurve Δ.nearDiagonal c fun t => (q t).1) :
    ∃ φ, ∃ κ : S i j → S i j → ZMod 2, ∀ᶠ a in 𝓝 0, ∃ r : MarkedPath (c (F.time a)),
      (markedMultiData (c (F.time a)) Δ).IsRegularPath 3 i j hij r ∧ pullbackPath (F.map a) r ∈ O ∧
        IsUpperRule (i := i) hjl m .hat S (c (F.time a)) Δ r (q (F.time a)).1 φ ∧
        ∀ x y, markedCount (D := M.pair i j hij) m (S i j) (c (F.time a)) r x y 0 = κ x y := by
  have hp : (2 : ℝ≥0∞) < 3 := by norm_num
  have hp' : (3 : ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top
  have hq' := fun t => (isNearlySymmetricPathFor_markedMultiData (c t) Δ hil).2 (q t).2.1
  obtain ⟨r₀, hr₀O, hr₀, hreg⟩ := exists_mem_of_holdsForGenericPath
    ((markedMultiData (c 0) Δ).pairData i j hij).toNearlySymmetricData
    ((markedMultiData (c 0) Δ).holdsForGenericPath_isRegularPath hp hp' hij) hP₀
    (interior_mem_nhds.2 hO)
  obtain ⟨φ, O₁, hO₁, O₂, hO₂, h⟩ := exists_nhds_isUpperRule F hc H hij hil
    (isLowPath_of_isRegularPath hreg _) ⟨hq' 0, (q 0).2.2⟩
  obtain ⟨O₃, hO₃, h'⟩ := exists_nhds_markedCount F hij (H.product (c 0)).one hS hreg m
  refine ⟨φ, fun x y => markedCount (D := M.pair i j hij) m (S i j) (c 0) r₀ x y 0, ?_⟩
  filter_upwards [h, h', hq.tendsto F.time F.support F.map _ _ F.contDiff_time F.time_eq
    F.support_subset F.isTrivialisedFamily hO₂, F.eventually_exists_isRegularPath hc hij hp hp'
      hreg.path (inter_mem (mem_interior_iff_mem_nhds.1 hr₀O) (inter_mem hO₁ hO₃))]
    with a h h' hqa ⟨r, hr, hrO, hr₁, hr₃⟩
  exact ⟨r, hr, hrO, h r _ hr.path (hq' _) hr₁ hqa, h' r hr hr₃⟩

end RefinedNotions.OpenBookClass
