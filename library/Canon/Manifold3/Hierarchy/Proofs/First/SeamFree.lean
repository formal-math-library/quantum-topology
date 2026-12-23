/-
Injective coordinates of the double that avoid the seam.
-/
import Canon.Bridge.Proofs.Manifold3.Irreducible
import Canon.Lemmas.NormalSurfaces.Haken.Hierarchy.InjectiveCoordinates
import Canon.Lemmas.NormalSurfaces.Haken.Hierarchy.JoinList
import Canon.Lemmas.NormalSurfaces.Haken.Hierarchy.NormalBelow
import Canon.Lemmas.NormalSurfaces.Haken.Retriangulate.CutSurface
import Canon.Lemmas.NormalSurfaces.Haken.Trace.Coordinates
import Canon.Manifold3.Hierarchy.Proofs.First.DoubleGluing
import Canon.Manifold3.Hierarchy.Proofs.First.DoubleGroup
import Canon.Manifold3.Hierarchy.Proofs.First.SeamPosition

/-!
# Injective coordinates off the seam

A listed irreducible manifold with injective boundary and no boundary sphere is doubled.  The
level around the boundary, pulled back by the fold, has injective zeros, one copy in each half,
with an obstructed homomorphism, and is negative on the seam.  Normalisation and the passage to
two-sided injective coordinates cross only edges that it crosses, so the surface of these
coordinates is disjoint from the seam.

## Main results

* `NormalSurfaces.Haken.Hierarchy.exists_seamFree_coordinates`.
-/

open Set Function Topology NormalSurface NormalSurfaces.Retriangulate TetrahedralGluing Manifold3
open AbstractSimplicialComplex (closedFace closedFace_mono)

namespace NormalSurfaces.Haken.Hierarchy

/-- An edge on which the function is negative has no switch in its state. -/
theorem switchCount_traceState_eq_zero {τ : Type} {g : TetrahedralGluing τ} {N : ℕ}
    {f : g.space → ℝ} (hf : IsInGeneralPosition g f) (hN : IsFine g f N) {t : τ} {p q : Fin 4}
    (h : ∀ z : stdSimplex ℝ (Fin 4), (∀ c, c ≠ p → c ≠ q → (z : Fin 4 → ℝ) c = 0) →
      readTetrahedron f t z < 0) : (traceState hf hN).switchCount t p q = 0 := by
  classical
  have hout : ∀ x : Point N, x.OnEdge p q → x ∉ (traceState hf hN).pts t := fun x hx hm =>
    (show 0 < readTetrahedron f t (gridPlace x) from hm).asymm <| h _ fun c hp hq => by
      show (x.1 c : ℝ) / (N + 1) = 0
      simp [hx c hp hq]
  refine Nat.count_iff_forall_not.2 fun j _ ⟨x, y, hx, hy, _, _, hne⟩ => hne ?_
  exact iff_of_false (hout x hx) (hout y hy)

/-- No flat disc meets a face whose edges are not crossed. -/
theorem notMem_flatBand_of_edgeCount {τ : Type} {g : TetrahedralGluing τ}
    {y : τ × Fin 10 → ℕ} (hy : IsFlatCoordinates g y) {u : τ} {a : Fin 4}
    (h : ∀ b c (hbc : b ≠ c), b ≠ a → c ≠ a → edgeCount y ⟨(u, b, c), hbc⟩ = 0)
    {z : stdSimplex ℝ (Fin 4)} (hz : (z : Fin 4 → ℝ) a = 0) : z ∉ flatBand y u {0} := by
  rintro ⟨k, j, hj, hl⟩
  have hj' : 0 < y (u, k.castLE (by norm_num)) := Nat.zero_lt_of_lt hj
  rcases eq_or_ne k.val a.val with hka | hka
  · have hsep := (by decide : ∀ (a b : Fin 4) (k : Fin 7), k.val = a.val → b ≠ a →
      b ∉ separatedCorners k)
    have hle : ((y (u, k.castLE (by norm_num)) : ℝ) + 1) ≤ discLevel y u k z :=
      calc ((y (u, k.castLE (by norm_num)) : ℝ) + 1)
          = ∑ b, (z : Fin 4 → ℝ) b * ((y (u, k.castLE (by norm_num)) : ℝ) + 1) := by
            rw [← Finset.sum_mul, show ∑ b, (z : Fin 4 → ℝ) b = 1 from stdSimplex.sum_eq_one z,
              one_mul]
        _ ≤ ∑ b, (z : Fin 4 → ℝ) b * discWeight y u k b :=
            Finset.sum_le_sum fun b _ => by
              rcases eq_or_ne b a with rfl | hb
              · simp [hz]
              · exact mul_le_mul_of_nonneg_left
                  ((hy.isLevelSplit u k).le b (hsep a b k hka hb)) (z.2.1 b)
        _ = discLevel y u k z := (discLevel_eq_sum k _).symm
    have hj1 : (j : ℝ) + 1 ≤ y (u, k.castLE (by norm_num)) := by
      exact_mod_cast Nat.succ_le_of_lt hj
    rw [mem_singleton_iff] at hl
    linarith
  · obtain ⟨b, c, hba, hca, hbc, hk⟩ := (by decide : ∀ (a : Fin 4) (k : Fin 7), k.val ≠ a.val →
      ∃ b c : Fin 4, b ≠ a ∧ c ≠ a ∧ b ≠ c ∧
        arcNumber (k.castLE (Nat.le.intro (k := 3) rfl)) a b = 1) a k hka
    have he := (edgeCount_eq y ⟨(u, b, c), hbc⟩ hba.symm hca.symm).symm.trans (h b c hbc hba hca)
    have hle : y (u, k.castLE (by norm_num)) ≤ arcSum y (u, a) b :=
      le_trans (by rw [hk, one_mul]) (Finset.single_le_sum
        (f := fun l => arcNumber l a b * y (u, l)) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ (k.castLE (by norm_num))))
    dsimp only at he
    omega

variable {d : ℕ × List (List ℕ)} {V : Fin (tetraList d).length → Fin 4 → Fin (d.1 + 1)}

/-- A boundary point lies on a face that no further tetrahedron shares. -/
private theorem exists_boundaryFace (hV : ∀ t, Injective (V t))
    (hrange : ∀ t u, range (V t) = range (V u) → t = u)
    (hspace : tetrahedraSpace d = ⋃ t, (fun z : stdSimplex ℝ (Fin 4) => placeMap V t z) '' univ)
    (hM : TopManifold.IsTopologicalManifold 3 (tetrahedraSpace d)) {p : tetrahedraSpace d}
    (hp : p ∈ TopManifold.boundary 3 (tetrahedraSpace d)) :
    ∃ t a, ∃ z : stdSimplex ℝ (Fin 4), ¬HasOther V t a ∧ (z : Fin 4 → ℝ) a = 0 ∧
      placeMap V t z = (p : Fin (d.1 + 1) → ℝ) := by
  classical
  have hset : Injective (tetraSet V) := fun t u h => hrange t u (by
    simpa [tetraSet] using congrArg (fun s : Finset (Fin (d.1 + 1)) => (s : Set (Fin (d.1 + 1)))) h)
  have hspan : tetrahedraSpace d = (tetraSpan V).space := by
    rw [hspace, space_tetraSetComplex]
    exact iUnion_congr fun t => image_placeMap_eq_closedFace hV t
  have hface : ∀ W : Set (Fin (d.1 + 1) → ℝ), W = (tetraSpan V).space →
      TopManifold.IsTopologicalManifold 3 W → ∀ w ∈ TopManifold.boundary 3 W, ∃ t a,
        ¬HasOther V t a ∧ (w : Fin (d.1 + 1) → ℝ) ∈ closedFace (triangleSet V t a) := by
    rintro _ rfl hW
    exact (degree_triangle hV hset hW).2.2
  obtain ⟨t, a, hno, hpt⟩ := hface _ hspan hM p hp
  obtain ⟨z, hz⟩ := IsPairingOf.exists_toRealisation_eq hV
    (closedFace_mono (triangleSet_subset t a) hpt)
  refine ⟨t, a, z, hno, ?_, (toRealisation_eq_placeMap t z).symm.trans hz⟩
  refine (IsPairingOf.toRealisation_apply_vertex hV ⟨t, z⟩ a).symm.trans ?_
  rw [hz]
  refine hpt.2 _ fun h => ?_
  obtain ⟨b, hb, e⟩ := (mem_triangleSet V).1 h
  exact hb (hV t e)

/-- **The double of a listed manifold with injective boundary has two-sided injective coordinates
whose surface misses the seam.** -/
theorem exists_seamFree_coordinates (hd : IsTetrahedronList d)
    (hX : Canon.IsOrientableManifold 3 (tetrahedraSpace d))
    [ConnectedSpace (tetrahedraSpace d)] (hi : Manifold3.IsIrreducible (tetrahedraSpace d))
    (hb : (TopManifold.boundary 3 (tetrahedraSpace d)).Nonempty)
    (hinj : Manifold3.IsPi1Injective (TopManifold.boundary 3 (tetrahedraSpace d)))
    (hsph : ∀ x ∈ TopManifold.boundary 3 (tetrahedraSpace d),
      IsEmpty (connectedComponentIn (TopManifold.boundary 3 (tetrahedraSpace d)) x ≃ₜ
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
    (hlab : ∀ (t : Fin (tetraList d).length) (b : Fin 4), cornerLabel (tetraList d) t b = V t b) :
    ∃ (g : TetrahedralGluing (Fin ((tetraList d).length + (tetraList d).length)))
      (fold : C(g.space, tetrahedraSpace d)) (i₀ i₁ : C(tetrahedraSpace d, g.space))
      (y : Fin ((tetraList d).length + (tetraList d).length) × Fin 10 → ℕ),
      TopManifold.IsClosedManifold 3 g.space ∧
      (∀ t a j, j ≠ t → triangleSet V t a ⊆ tetraSet V j →
        (g.partner (Fin.castAdd _ t, a)).1 = Fin.castAdd _ j ∧
          (g.partner (Fin.natAdd _ t, a)).1 = Fin.natAdd _ j) ∧
      (∀ t a, (∀ j, j ≠ t → ¬triangleSet V t a ⊆ tetraSet V j) →
        g.partner (Fin.castAdd _ t, a) = (Fin.natAdd _ t, a) ∧
          g.vertexMap (Fin.castAdd _ t, a) = 1) ∧
      (∀ t z, (fold (Quot.mk g.Glued ⟨Fin.castAdd _ t, z⟩) : Fin (d.1 + 1) → ℝ) = placeMap V t z ∧
        (fold (Quot.mk g.Glued ⟨Fin.natAdd _ t, z⟩) : Fin (d.1 + 1) → ℝ) = placeMap V t z) ∧
      (∀ t z, i₀ (fold (Quot.mk g.Glued ⟨Fin.castAdd _ t, z⟩)) =
          Quot.mk g.Glued ⟨Fin.castAdd _ t, z⟩ ∧
        i₁ (fold (Quot.mk g.Glued ⟨Fin.natAdd _ t, z⟩)) =
          Quot.mk g.Glued ⟨Fin.natAdd _ t, z⟩) ∧
      (∀ x, fold (i₀ x) = x ∧ fold (i₁ x) = x) ∧ range i₀ ∪ range i₁ = univ ∧
      (∀ x z, i₀ x = i₁ z ↔ x = z ∧ x ∈ TopManifold.boundary 3 (tetrahedraSpace d)) ∧
      IsFlatCoordinates g y ∧ g.IsConnectedCoordinates y ∧ g.IsCoorientable y ∧
      ¬ g.HasEulerCharacteristic y 2 ∧ Manifold3.IsPi1Injective (flatSurface y g) ∧
      Disjoint (flatSurface y g) (range i₀ ∩ range i₁) := by
  classical
  obtain ⟨V', hV', hVinj, hrange, -, -, hspace⟩ := exists_cornerLabels hd
  obtain rfl : V' = V :=
    funext fun t => funext fun b => Fin.ext ((hV' t b).symm.trans (hlab t b))
  have hM := TopManifold.IsTopologicalManifold.ofOther hX.1
  obtain ⟨g, fold, i₀, i₁, hrev, hpath, hcl, hsl, hsame, hmirror, hfold, hsec, hfi, hcov, hglue⟩ :=
    exists_doubleGluing hVinj hrange hspace hM hb
  have hbe := hM.boundary_eq_other
  have := g.t2Space_space
  have := g.compactSpace_space
  have : CompactSpace (tetrahedraSpace d) := compactSpace_tetrahedraSpace
  have := (TopManifold.isClosedManifold_iff_isTopologicalManifold.1 hcl).1.toOther
    |>.locallyPathConnectedSpace
  obtain ⟨F, hpos, hneg, hinjF, hlocF, hobF⟩ := exists_seamPosition hVinj hspace hX (hbe ▸ hb)
    (hbe ▸ hinj) (hbe ▸ hsph) g fold i₀ i₁ hfold hfi hcov hglue
  -- coordinates below its state
  obtain ⟨N, hN⟩ := exists_isFine hpos
  obtain ⟨x₀⟩ := hpath.nonempty
  have hinj' := homotopic_refl_of_isPi1Injective hinjF
  obtain ⟨R, x, hc, ho, hxR, hle, hx, hxc, hx7, hD, hns⟩ :=
    exists_normal_below hrev (isEdgePlaced_faceTranslation x₀) (traceState hpos hN)
      (develops_traceState hpos hN x₀ hsl hinj') (not_isSpherical_traceState hpos hN hsl hinj' hobF)
  have hG : ∀ a : FundamentalGroup g.space x₀, a * a = 1 → a = 1 := fun a ha =>
    eq_one_of_mul_self_double hsl hX (hi.toOther hM) (hbe ▸ hb) (hbe ▸ hsph) fold i₀ i₁ hfi hcov
      hglue ha
  obtain ⟨y, hy, hcon, hco, hne, hzero, hS⟩ :=
    exists_injective_coordinates hrev x₀ hG hx hxc hx7 hD hns
  refine ⟨g, fold, i₀, i₁, y, hcl, hsame, hmirror, hfold, hsec, hfi, hcov, hglue, hy, hcon, hco,
    hne, hS _ (hasPieceCoordinates_flatSurface hy),
    Set.disjoint_left.2 fun P hPy ⟨⟨p, hp⟩, q, hq⟩ => ?_⟩
  -- a seam face is not crossed
  obtain ⟨t, a, z, hno, hza, hz⟩ :=
    exists_boundaryFace hVinj hrange hspace hM ((hglue p q).1 (hp.trans hq.symm)).2
  have hzy : z ∈ flatBand y (Fin.castAdd _ t) {0} := by
    rw [← hy.tetrahedronPart_flatSurface]
    show Quot.mk g.Glued ⟨Fin.castAdd _ t, z⟩ ∈ flatSurface y g
    have e : fold (Quot.mk g.Glued ⟨Fin.castAdd _ t, z⟩) = p :=
      Subtype.ext ((hfold t z).1.trans hz)
    rw [← (hsec t z).1, e, hp]
    exact hPy
  refine notMem_flatBand_of_edgeCount hy (fun b c hbc hba hca => hzero _ ?_) hza hzy
  rw [hxR.edgeCount_eq (State.hasNoReturn_of_isClosed_of_isOpen hc ho), ← Nat.le_zero]
  refine (hle _ b c hbc).trans
    (switchCount_traceState_eq_zero hpos hN fun w hw => hneg _ (hbe ▸ ?_)).le
  obtain ⟨h1, h2⟩ := hmirror t a fun j hj hjs => hno ⟨j, hj, hjs⟩
  have hwa : (w : Fin 4 → ℝ) a = 0 := hw a hba.symm hca.symm
  have e : (Quot.mk g.Glued ⟨Fin.castAdd _ t, w⟩ : g.space) =
      Quot.mk g.Glued ⟨Fin.natAdd _ t, w⟩ :=
    Quot.sound ⟨a, hwa, congrArg Prod.fst h1, fun l => by rw [h2]; rfl⟩
  rw [← (hsec t w).1, ← (hsec t w).2] at e
  exact ((hglue _ _).1 e).2

end NormalSurfaces.Haken.Hierarchy
