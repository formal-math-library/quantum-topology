/-
Triangle maps in the hat flavour along curves of marked surfaces.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.NonzeroProducts.Proofs.NearbyTriangles
import Canon.Lemmas.FurtherProofs.FloerNaturality.Surgeries.Proofs.SurgeryExchanges

/-!
# Triangle maps in the hat flavour on nearby marked surfaces

On an admissible multi-diagram the triangle maps in the hat flavour count triangles that avoid the
basepoint.  Their classes are bounded, so the maps do not change along a smooth curve of marked
surfaces when the paths at the vertices move continuously.

## Main results

* `RefinedNotions.exists_nhds_avoidingTriangles`: the numbers of triangles on nearby surfaces.
* `RefinedNotions.isCornerRule_hat`: the triangle maps with a top generator at the second vertex.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Function Filter HeegaardFloer HeegaardFloer.PathCoefficients
  HeegaardFloer.ModuliTransport FloerAnalysis FloerAnalysis.SymFamily
  FurtherTheory.FloerNaturality FurtherProofs.FloerNaturality FurtherProofs.ContactClass
open FurtherTheory.FloerNaturality.Associativity (triangles triangles_of_neg)
open FloerTheory.TriangleEdges (cornerSum)

noncomputable section

namespace RefinedNotions

variable {N : ℕ} {M : MultiDiagram N} {i j l : Fin N} {Δ : MultiAnalyticData M}
  {c : ℝ → MarkedSurface M.Surface} [Fact (1 ≤ (3 : ℝ≥0∞))]

/-- **Triangles that avoid the basepoint persist** between corners in three sets, for all paths near
those at the vertices of a regular family. -/
theorem exists_nhds_avoidingTriangles (T : NearbyMulti Δ c) (hij : i ≠ j) (hjl : j ≠ l)
    (hil : i ≠ l) (hk : M.k = 1) (hM : (markedMulti M (c 0)).IsAdmissible)
    {L : Fin N → Fin N → MarkedPath (c 0)} {G₁ : Set (M.Generator i j)} {G₂ : Set (M.Generator j l)}
    {G₃ : Set (M.Generator i l)}
    (hL₀ : IsNearlySymmetricPathFor SymmetricProductSpace.mk (markedMultiData (c 0) Δ).nearDiagonal
      (markedMultiData (c 0) Δ).metric (L i j))
    (hL₁ : IsNearlySymmetricPathFor SymmetricProductSpace.mk (markedMultiData (c 0) Δ).nearDiagonal
      (markedMultiData (c 0) Δ).metric (L j l))
    (hL₂ : IsNearlySymmetricPathFor SymmetricProductSpace.mk (markedMultiData (c 0) Δ).nearDiagonal
      (markedMultiData (c 0) Δ).metric (L i l))
    (h₀ : HasPositiveIndexOn (markedMulti M (c 0)) (L i j) (markedPoint M (c 0) i j '' G₁))
    (h₁ : HasPositiveIndexOn (markedMulti M (c 0)) (L j l) (markedPoint M (c 0) j l '' G₂))
    (h₂ : HasPositiveIndexOn (markedMulti M (c 0)) (L i l) (markedPoint M (c 0) i l '' G₃))
    {K₀ : (markedMulti M (c 0)).FamilyOn}
    (hK₀ : (markedMultiData (c 0) Δ).IsRegularFamily 3 L i j l K₀) :
    ∃ O₀ ∈ 𝓝 (L i j), ∃ O₁ ∈ 𝓝 (L j l), ∃ O₂ ∈ 𝓝 (L i l), ∀ᶠ a in 𝓝 0,
      ∀ L' : Fin N → Fin N → MarkedPath (c (T.time a)),
        IsNearlySymmetricPathFor SymmetricProductSpace.mk
          (markedMultiData (c (T.time a)) Δ).nearDiagonal
          (markedMultiData (c (T.time a)) Δ).metric (L' i j) →
        IsNearlySymmetricPathFor SymmetricProductSpace.mk
          (markedMultiData (c (T.time a)) Δ).nearDiagonal
          (markedMultiData (c (T.time a)) Δ).metric (L' j l) →
        IsNearlySymmetricPathFor SymmetricProductSpace.mk
          (markedMultiData (c (T.time a)) Δ).nearDiagonal
          (markedMultiData (c (T.time a)) Δ).metric (L' i l) →
        pullbackPath (T.map a) (L' i j) ∈ O₀ → pullbackPath (T.map a) (L' j l) ∈ O₁ →
        pullbackPath (T.map a) (L' i l) ∈ O₂ →
        ∃ K, (markedMultiData (c (T.time a)) Δ).IsRegularFamily 3 L' i j l K ∧
          ∀ (m : Fin M.k), ∀ x ∈ G₁, ∀ y ∈ G₂, ∀ v ∈ G₃,
            triangles (D := markedMulti M (c (T.time a))) m K (markedPoint M _ i j x)
                (markedPoint M _ j l y) (markedPoint M _ i l v) 0 =
              triangles (D := markedMulti M (c 0)) m K₀ (markedPoint M _ i j x)
                (markedPoint M _ j l y) (markedPoint M _ i l v) 0 := by
  have hp : (2 : ℝ≥0∞) < 3 := by norm_num
  have hp' : (3 : ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top
  obtain ⟨σ, hσ⟩ := T.exists_holomorphic
  have hsub : Subsingleton (Fin M.k) := by
    rw [hk]
    infer_instance
  let m₀ : Fin M.k := ⟨0, hk ▸ zero_lt_one⟩
  have hw : (markedMulti M (c 0)).w m₀ ∉ ⋃ a, familySet (markedMulti M (c 0)).curve a :=
    (markedMultiData (c 0) Δ).marked_finite_and_off.2 _ ((markedMultiData (c 0) Δ).w_mem m₀)
  obtain ⟨B, hB⟩ := exists_bound_triangle (markedMultiData (c 0) Δ) hk hM hij hjl hil m₀
  obtain ⟨O, hO, O₀, hO₀, O₁, hO₁, O₂, hO₂, h⟩ :=
    exists_nhds_forall_triangleLevelCount_eq_of_isRegularFamily (D := markedMulti M (c 0))
      (Δ := markedMultiData (c 0) Δ) T.isTrivialisedFamily hσ T.support_subset hij hjl hil hp hp' hk
      hL₀ hL₁ hL₂ hK₀ h₀ h₁ h₂ (M := B) hw (Λ := {0})
      fun x _ y _ v _ ψ _ ⟨n, hn, hψ⟩ h0 => hB x y v ψ (mem_singleton_iff.1 hn ▸ hψ) h0
  refine ⟨O₀, hO₀, O₁, hO₁, O₂, hO₂, ?_⟩
  filter_upwards [hO] with a ha L' hL₀' hL₁' hL₂' hO₀' hO₁' hO₂'
  have hcurve : ∀ i, range ∘ (diagramAt (Δ := markedMultiData (c 0) Δ) T.isTrivialisedFamily
      (mem_univ a)).curve i = range ∘ (markedMulti M (c (T.time a))).curve i := fun i =>
    funext fun k => congrArg range
      (funext fun s => congrArg (c (T.time a)).map ((c 0).map.symm_apply_apply (M.curve i k s)))
  have hV : (dataAt (Δ := markedMultiData (c 0) Δ) T.isTrivialisedFamily (mem_univ a)
      T.support_subset).nearDiagonal = (markedMultiData (c (T.time a)) Δ).nearDiagonal :=
    T.image_nearDiagonal a
  have hmarked : (dataAt (Δ := markedMultiData (c 0) Δ) T.isTrivialisedFamily (mem_univ a)
      T.support_subset).marked = (markedMultiData (c (T.time a)) Δ).marked := by
    show (c 0).map.symm.trans (c (T.time a)).map '' ((c 0).map '' Δ.marked) =
      (c (T.time a)).map '' Δ.marked
    rw [image_image]
    exact image_congr fun x _ => congrArg (c (T.time a)).map ((c 0).map.symm_apply_apply x)
  have h' := h a ha (mem_univ a) (L' i j) (L' j l) (L' i l)
  rw [hV, hmarked, hcurve i, hcurve j, hcurve l] at h'
  set Δ' := markedMultiData (c (T.time a)) Δ
  obtain ⟨K, hK, hKc⟩ := h' hL₀' hL₁' hL₂' hO₀' hO₁' hO₂' (Δ'.IsRegularFamily 3 L' i j l)
    fun R hR => by
      obtain ⟨hex, U, hU, hd, hUP⟩ := Δ'.holdsForGenericTriangleFamily_hasRegularTriangles hij hjl
        hil hL₀' hL₁' hL₂' hp hp' (fun R _ => Δ'.hasTriangleCoefficients hij hjl _ _ _ R)
        (fun R _ => Δ'.hasTriangleFredholm hij hjl hil hL₀' hL₁' hL₂' hp hp' R) R hR
      exact ⟨hex, U, hU, hd, fun K hK => ⟨hUP K hK, R, hR, K.2⟩⟩
  refine ⟨K, hK, fun m x hx y hy v hv => ?_⟩
  obtain rfl : m = m₀ := Subsingleton.elim _ _
  have h2 := hKc _ (mem_image_of_mem _ hx) _ (mem_image_of_mem _ hy) _ (mem_image_of_mem _ hv) 0
    (mem_singleton 0)
  have hwa : (c 0).map.symm.trans (c (T.time a)).map ((markedMulti M (c 0)).w m₀) =
      (markedMulti M (c (T.time a))).w m₀ :=
    congrArg (c (T.time a)).map ((c 0).map.symm_apply_apply (M.w m₀))
  rwa [T.map_markedPoint, T.map_markedPoint, T.map_markedPoint, hwa] at h2

variable {m : Fin M.k} {S : ∀ a b : Fin N, Set (M.Generator a b)} {hjl : j ≠ l}

/-- **The triangle maps with a top generator** at the second vertex do not change along marked
surfaces, in the hat flavour of an admissible multi-diagram. -/
theorem isCornerRule_hat (H : IsTopCorner M m .hat S i hjl) (hM : M.IsAdmissible) (hij : i ≠ j)
    (hil : i ≠ l) : IsCornerRule (M := M) hij hil m (IsUpperRule hjl m .hat S) where
  toIsLocalRule := H.isLocalRule hij hil
  persists := by
    rintro Δ c r q hr hq
    have hp : (2 : ℝ≥0∞) < 3 := by norm_num
    have hp' : (3 : ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top
    have hr' := fun t => (isNearlySymmetricPathFor_markedMultiData (c t) Δ hij).2 (r t).2.1
    have hq' := fun t => (isNearlySymmetricPathFor_markedMultiData (c t) Δ hil).2 (q t).2.1
    obtain ⟨Q, hQ⟩ := exists_regularPath (markedMultiData (c 0) Δ) hjl
    obtain ⟨θ₀, hθ₀⟩ := H.top (c 0) Δ Q hQ
    obtain ⟨θ, rfl⟩ := (bijective_relabel (markedPoint M (c 0) j l)).2 θ₀
    obtain ⟨L, K₀, e₀, rfl, e₂, hK₀⟩ :=
      exists_isRegularFamily_of_isPath hij hjl hil (hr' 0) hQ.path (hq' 0)
    obtain ⟨F⟩ := nonempty_nearbyMulti (Δ := Δ) hr.isSurfaceFamily
    have G := H.product (c 0)
    have h₀ : IsLowPath (markedMultiData (c 0) Δ) 3 hij (markedPoint M (c 0) i j '' S i j)
        (L i j) := e₀ ▸ ⟨hr' 0, (r 0).2.2⟩
    have h₁ := isLowPath_of_isRegularPath hQ (torsionGenerators (markedMulti M (c 0)) m j l)
    have h₂ : IsLowPath (markedMultiData (c 0) Δ) 3 hil (markedPoint M (c 0) i l '' S i l)
        (L i l) := e₂ ▸ ⟨hq' 0, (q 0).2.2⟩
    obtain ⟨O₀, hO₀, O₁, hO₁, O₂, hO₂, h⟩ := exists_nhds_avoidingTriangles F hij hjl hil G.one
      (isAdmissible_marked hM _) h₀.path h₁.path h₂.path (h₀.hasPositiveIndexOn hp hp' G.fst.closed)
      (image_markedPoint_torsionGenerators m hjl (c 0) ▸
        h₁.hasPositiveIndexOn hp hp' G.snd.closed)
      (h₂.hasPositiveIndexOn hp hp' G.top.closed) hK₀
    have hlim := fun {s : ∀ t, MarkedPath (c t)} (hs : IsContinuousCurve Δ.nearDiagonal c s) =>
      hs.tendsto F.time F.support F.map _ _ F.contDiff_time F.time_eq F.support_subset
        F.isTrivialisedFamily
    refine ⟨levelMap (fun (x : S i j) (v : S i l) => cornerSum (fun x y v =>
      triangles (D := markedMulti M (c 0)) m K₀ (markedPoint M (c 0) i j x)
        (markedPoint M (c 0) j l y) (markedPoint M (c 0) i l v)) θ x.1 v.1) Flavour.hat.levels,
      F.eventually_of ?_⟩
    filter_upwards [h, hlim hr (e₀ ▸ hO₀), hlim hq (e₂ ▸ hO₂),
      F.eventually_exists_isMarkedTop hp hp' G.one hr.isSurfaceFamily H.order h₁ hO₁]
      with a ha hra hqa ⟨P, hP, htop, hPO⟩
    obtain ⟨L', g₀, rfl, g₂⟩ :=
      exists_trianglePaths_eq (D := markedMulti M (c (F.time a))) hij hjl (r _).1 P (q _).1
    obtain ⟨K, hK, heq⟩ := ha L' (g₀ ▸ hr' _) hP.path (g₂ ▸ hq' _) (g₀ ▸ hra) hPO (g₂ ▸ hqa)
    have h := isUpperMap_rightProduct (D := markedMulti M (c (F.time a))) (m := m) (f := .hat) hij
      hjl hK (S₁ := markedPoint M _ i j '' S i j) (S₃ := markedPoint M _ i l '' S i l)
      (θ := relabel (ZMod 2) _ (markedPoint M _ j l) θ) (htop θ hθ₀) hP
    refine ⟨_, h.congr g₀ g₂, ?_⟩
    rw [FlavourLevels.levelMap_hat_congr (b := fun (x : S i j) (v : S i l) n => _) fun x v => ?_]
    · exact isReadOn_levelMap fun _ _ _ => rfl
    symm
    refine (Finsupp.sum_mapDomain_index (fun _ => zero_mul _) fun _ _ _ => add_mul _ _ _).trans
      (Finsupp.sum_congr fun y hy => congrArg (_ * ·) ?_)
    show triangles (D := markedMulti M (c (F.time a))) m K _ _ _ (0 + (y.2 : ℤ)) =
      triangles (D := markedMulti M (c 0)) m K₀ _ _ _ (0 + (y.2 : ℤ))
    rcases (show (y.2 : ℤ) ≤ 0 from y.2.2).eq_or_lt with h0 | h0
    · rw [h0, add_zero]
      exact heq m x.1 x.2 y.1 (mem_torsionGenerators_of_isMarkedTop hjl hθ₀ hy) v.1 v.2
    · rw [zero_add, triangles_of_neg hK₀ m _ _ _ h0]
      exact triangles_of_neg hK m _ _ _ h0

end RefinedNotions

end
