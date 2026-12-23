/-
The classical limit of the trace of a knot whose curve crosses an interior edge.
-/
import Canon.Lemmas.QuantumTrace.Classical.TraceSum
import Canon.Lemmas.QuantumTrace.SLn.Classical.CrossingWords
import Canon.Lemmas.QuantumTrace.SLn.Classical.DoublePointParity
import Canon.Lemmas.QuantumTrace.SLn.Classical.OffWallKnot
import Canon.Lemmas.QuantumTrace.SLn.Classical.PieceLifts
import Canon.Lemmas.QuantumTrace.SLn.Classical.VerticalArcsValue
import Canon.Lemmas.QuantumTrace.SLn.Classical.VerticalPosition
import Canon.Lemmas.QuantumTrace.SLn.SmallVertex
import Canon.Lemmas.QuantumTrace.SLn.Tighten.Clause
import Canon.Lemmas.QuantumTrace.SLn.TraceArcValues
import Canon.Lemmas.Skein.SLnCut.Descent

/-!
# The value of a knot over a curve which meets an interior edge

The state sum over the triangles of a vertically framed knot in short position is the trace of
the product of the matrices of its pieces.  So the value of a quantum trace at `q = 1` is the value
of a cut curve freely homotopic to the given one, with the sign of the self-crossings.

## Main statements

* `Surface.IsGenericLoop.comp_diffeomorph`: diffeomorphisms keep generic loops.
* `Skein.exists_eval_mk_verticalKnot_eq_routeValue`: the value.
-/

open scoped Manifold ContDiff
open Set Function Surface Surface.IdealTriangulation

universe u v t

noncomputable section

namespace Skein.SnakePaths

variable {F : Type*}

/-- The pieces from consecutive steps listed with their starting and ending times. -/
private theorem piecesFrom_range' (f : ℕ → F) (a b : ℕ → Fin 3) (σ : ℕ → ℝ) (n k : ℕ) :
    piecesFrom ((List.range' k n).map fun j => ((f j, a j, b j), σ j)) (σ (k + n)) =
      (List.range' k n).map fun j => (((f j, a j), σ j), ((f j, b j), 1 - σ (j + 1))) := by
  induction n generalizing k with
  | zero => simp [piecesFrom]
  | succ n ih =>
    have h := ih (k + 1)
    rw [show k + 1 + n = k + (n + 1) by omega] at h
    have hn : nextPos ((List.range' (k + 1) n).map fun j => ((f j, a j, b j), σ j))
        (σ (k + (n + 1))) = σ (k + 1) := by
      cases n with
      | zero => simp [nextPos]
      | succ n => simp [List.range'_succ, nextPos]
    rw [List.range'_succ, List.map_cons, piecesFrom, h, hn, List.map_cons]
    rfl

/-- The pieces of a closed curve given by sequences of steps and positions. -/
theorem pieces_range {f : ℕ → F} {a b : ℕ → Fin 3} {σ : ℕ → ℝ} {m : ℕ} (hm : 0 < m) :
    pieces ((List.range m).map fun j => ((f j, a j, b j), σ j)) =
      List.ofFn fun j : Fin m =>
        (((f j, a j), σ j), ((f j, b j), 1 - σ (((j : ℕ) + 1) % m))) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  -- the positions continued with period `n + 1`
  have hL : ((List.range (n + 1)).map fun j => ((f j, a j, b j), σ j)) =
      (List.range (n + 1)).map fun j => ((f j, a j, b j), σ (j % (n + 1))) :=
    List.map_congr_left fun j hj => by rw [Nat.mod_eq_of_lt (List.mem_range.1 hj)]
  rw [hL, pieces, List.range_eq_range']
  have hw : nextPos ((List.range' 0 (n + 1)).map fun j => ((f j, a j, b j), σ (j % (n + 1)))) 0 =
      σ ((0 + (n + 1)) % (n + 1)) := by
    simp [List.range'_succ, nextPos]
  rw [hw, piecesFrom_range' f a b (fun j => σ (j % (n + 1))), ← List.range_eq_range',
    List.ofFn_eq_map]
  refine List.ext_getElem (by simp) fun j h1 h2 => ?_
  simp only [List.length_map, List.length_range] at h1
  simp [Nat.mod_eq_of_lt h1]

end Skein.SnakePaths

namespace Surface

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S]

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- **A diffeomorphism carries a generic loop to a generic loop.** -/
theorem IsGenericLoop.comp_diffeomorph {α : C(AddCircle (1 : ℝ), S)}
    (hα : IsGenericLoop (𝓡∂ 2) α) (φ : S ≃ₘ⟮𝓡∂ 2, 𝓡∂ 2⟯ S) :
    IsGenericLoop (𝓡∂ 2) ((φ.toHomeomorph : C(S, S)).comp α) :=
  (isGenericLoop_comp_iff (φ := (φ.toHomeomorph : C(S, S))) φ.contMDiff
    (fun x => (φ.mfderivToContinuousLinearEquiv (by simp) x).injective) hα.1
    φ.injective.injOn).2 hα

end Surface

namespace Skein

open SnakePaths FockGoncharovTorus RiseArcs

/-- Every assignment to the small vertices of a surface is pushed forward from a surface whose
faces are carried to its faces. -/
theorem FockGoncharovTorus.exists_pushValues_eq {S S₀ F E E₀ A : Type*} [TopologicalSpace S]
    [TopologicalSpace S₀] [Fintype F] [CommRing A] {n : ℕ} {lam : IdealTriangulation S F E}
    {lam₀ : IdealTriangulation S₀ F E₀} {pr : S₀ → S}
    (hpr : ∀ f x, pr (lam₀.faceMap f x) = lam.faceMap f x) (x : lam.smallVertices n → Aˣ) :
    ∃ y, pushValues hpr y = x := by
  classical
  choose sec hsec using fun v : lam.smallVertices n => (by
    obtain ⟨⟨g, c⟩, hgc⟩ := v.2
    exact ⟨lam₀.smallVertex g c, Subtype.ext ((hpr g _).trans hgc)⟩ :
      ∃ v₀ : lam₀.smallVertices n, projectVertex hpr v₀ = v)
  refine ⟨fun v₀ => if sec (projectVertex hpr v₀) = v₀ then x (projectVertex hpr v₀) else 1,
    funext fun v => ?_⟩
  rw [pushValues, Finset.prod_eq_single (sec v)]
  · simp [hsec]
  · intro v₀ hv₀ hne
    simp only [(Finset.mem_filter.1 hv₀).2]
    rw [if_neg hne.symm]
  · simp [hsec]

open Classical in
/-- **The value of a knot whose curve meets an interior edge.**  Given splitting homomorphisms,
and on disjoint triangles the exchange of ends and the value of a returning arc, a quantum trace
at `q = 1` takes on a vertically framed knot over a generic loop, whose component in the interior
meets an interior edge, the value of a cut loop freely homotopic to it, with the sign of the
self-crossings, at any values `yF` in the faces whose products are the given ones. -/
theorem exists_eval_mk_verticalKnot_eq_routeValue {n : ℕ} (hn : 0 < n)
    (hsplit : ∀ (S S₀ : Type u) [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
      [IsManifold (𝓡∂ 2) ∞ S]
      [TopologicalSpace S₀] [ChartedSpace (EuclideanHalfSpace 2) S₀]
      [IsManifold (𝓡∂ 2) ∞ S₀]
      (o : Manifold.Orientation (𝓡∂ 2) S) (o₀ : Manifold.Orientation (𝓡∂ 2) S₀)
      (a b : Set S₀) (pr : S₀ → S), IsPuncturedBordered o → IsEdgeGluing o₀ o a b pr →
      ∃! θ : StatedSLnSkein n o ℂ ((1 : ℂˣ) ^ n) →ₐ[ℂ] StatedSLnSkein n o₀ ℂ ((1 : ℂˣ) ^ n),
        StatedSLnSkein.IsSplittingHom a b pr θ)
    {F : Type v} [Fintype F]
    (hlocal : ∀ (D : Type u) [TopologicalSpace D] [ChartedSpace (EuclideanHalfSpace 2) D]
      [IsManifold (𝓡∂ 2) ∞ D] (oD : Manifold.Orientation (𝓡∂ 2) D) (E₀ : Type t)
      (τ : IdealTriangulation D F E₀), τ.IsSmooth (𝓡∂ 2) oD →
      Injective (fun p : F × Fin 3 => τ.side p.1 p.2) →
        HasEndExchange n oD ℂ ((1 : ℂˣ) ^ n) (IsTransverseArc (D := D)) ∧
          ∀ y : τ.smallVertices n → ℂˣ, HasTurnValue n oD ℂ τ y)
    (Tr : ∀ (S : Type u) [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
        [IsManifold (𝓡∂ 2) ∞ S] (o : Manifold.Orientation (𝓡∂ 2) S)
        (F : Type v) (E : Type t) [Fintype F] (lam : Surface.IdealTriangulation S F E),
        lam.IsSmooth (𝓡∂ 2) o →
          (StatedSLnSkein n o ℂ ((1 : ℂˣ) ^ n) →ₐ[ℂ] FockGoncharovTorus ℂ (1 : ℂˣ) lam n))
    (hTr : IsSLnQuantumTrace n 1 Tr)
    {S : Type u} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
    [IsManifold (𝓡∂ 2) ∞ S] (o : Manifold.Orientation (𝓡∂ 2) S) {E : Type t}
    (lam : Surface.IdealTriangulation S F E) (h : lam.IsSmooth (𝓡∂ 2) o)
    {α : C(AddCircle (1 : ℝ), S)} (hα : IsGenericLoop (𝓡∂ 2) α)
    {W : FramedWeb (𝓡∂ 2) S n} (hW : W.IsVerticalKnot α)
    (hw : ∃ e, ¬ lam.IsBoundaryEdge e ∧ (lam.edgeSet e ∩
      connectedComponentIn ((𝓡∂ 2).interior S) (α ((0 : ℝ) : AddCircle (1 : ℝ)))).Nonempty)
    (x : lam.smallVertices n → ℂˣ) :
    ∃ yF : F → SmallVertex n → ℂˣ,
      (∀ v, x v = ∏ p ∈ (Finset.univ : Finset (F × SmallVertex n)).filter
        (fun p => lam.smallVertex p.1 p.2 = v), yF p.1 p.2) ∧
      ∃ (γ : ℝ → S) (m : ℕ) (t : ℕ → ℝ) (f : ℕ → F) (a b : ℕ → Fin 3)
        (y : ℕ → ℝ → Fin 3 → ℝ) (L : List (PlacedStep F)),
        lam.IsLiftedLoop γ m t f a b y ∧
        LoopHomotopic γ (fun s : ℝ => α (s : AddCircle (1 : ℝ))) ∧
        L.map Prod.fst = steps m f a b ∧ IsClosedRoute lam.IsMate L ∧ (ends L).Nodup ∧
        eval x (Tr S o F E lam h (StatedSLnSkein.mk o ℂ ((1 : ℂˣ) ^ n) W)) =
          signPow n (({p | ∃ a b, a ≠ b ∧ α a = p ∧ α b = p}.ncard : ℕ) : ZMod 2) *
            routeValue yF L := by
  have := lam.t2Space
  obtain ⟨φ, m, t, f, a, b, y, η, W', ⟨-, hφi, hint, htr, hc, hinj2⟩,
    ⟨hη, hηp, hηt, hord⟩, hiso, -, hfr, hv, hst⟩ := lam.exists_isotopic_isVerticalKnot_short h hW hw
  set β : C(AddCircle (1 : ℝ), S) := (φ.toHomeomorph : C(S, S)).comp α with hβ
  set γ : ℝ → S := fun s => φ (α (s : AddCircle (1 : ℝ))) with hγ
  have hβg : IsGenericLoop (𝓡∂ 2) β := hα.comp_diffeomorph φ
  have hγs : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ γ := hβg.1
  have hper : Periodic γ 1 := fun s => by simp [hγ]
  have hreg : ∀ s, mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) γ s ≠ 0 := fun s h0 => by
    refine hβg.2.1 s ?_
    show mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) γ s (1 : ℝ) = 0
    rw [h0]
    rfl
  have hinj : ∀ j, InjOn γ (Icc (t j) (t (j + 1))) := fun j =>
    (hinj2 j).mono (Icc_subset_Icc le_rfl (hc.strictMono.monotone (by omega)))
  have hl := hc.isLiftedLoop hγs.continuous hper
  -- the positions of the cut points
  have hlinj : ∀ j < m, InjOn ((fun j : ℕ => y j) j) (Icc (t j) (t ((j + 1 : ℕ) : ℤ))) := by
    intro j _ s hs s' hs' e
    push_cast at hs hs'
    obtain ⟨hm1, h1⟩ := hc.lift j s hs
    obtain ⟨hm2, h2⟩ := hc.lift j s' hs'
    refine hinj j hs hs' (h1.symm.trans (Eq.trans ?_ h2))
    exact congrArg _ (Subtype.ext e)
  obtain ⟨u, hchain, hnd, hturn, hpar⟩ := h.exists_positions_chordParity hβg hl
    (fun j _ s hs => by push_cast at hs; exact hc.pos_of_mem_Ioo j s hs) hlinj
  set L : List (PlacedStep F) :=
    (List.range m).map fun j : ℕ => ((f j, a j, b j), u j) with hL
  -- the disjoint triangles
  obtain ⟨D, _, _, _, oD, E₀, τ, hτ, pr, hpr, hsep, hsm, hpres, hsum⟩ :=
    exists_triangles_stateSum hn hsplit Tr hTr S o E lam h
  obtain ⟨hX, hT⟩ := hlocal D oD E₀ τ hτ hsep
  have hj : IsCutMap pr lam.interiorWall := isCutMap_of_faceMap hsep hsm hpres hpr
  -- the values on the triangles
  have hproj : ∀ g c, projectVertex hpr (τ.smallVertex g c) = lam.smallVertex (n := n) g c :=
    fun g c => Subtype.ext (hpr g _)
  obtain ⟨yD, hpush⟩ := exists_pushValues_eq hpr x
  set yF : F → SmallVertex n → ℂˣ := fun g c => yD (τ.smallVertex g c) with hyF
  refine ⟨yF, fun v => ?_, γ, m, fun j => t j, fun j => f j, fun j => a j, fun j => b j,
    fun j => y j, L, hl, ?_, by simp [hL, steps], hchain, hnd, ?_⟩
  · rw [← hpush, pushValues]
    symm
    refine Finset.prod_bij (fun p _ => τ.smallVertex p.1 p.2) (fun p hp => ?_)
      (fun p _ q _ e => Prod.ext_iff.2 ((τ.smallVertex_eq_iff_of_injective hsep).1 e))
      (fun v₀ hv₀ => ?_) fun _ _ => rfl
    · exact Finset.mem_filter.2 ⟨Finset.mem_univ _,
        (hproj p.1 p.2).trans (Finset.mem_filter.1 hp).2⟩
    · obtain ⟨⟨g, c⟩, hgc⟩ := v₀.2
      have hgc' : τ.smallVertex g c = v₀ := Subtype.ext hgc
      refine ⟨(g, c), Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, hgc'⟩
      rw [← hproj, hgc']
      exact (Finset.mem_filter.1 hv₀).2
  · exact AddCircle.loopHomotopic_of_homotopic
      (show β.Homotopic α from
        ContinuousMap.Homotopic.symm (by simpa using hφi.isotopicB.homotopic.comp (.refl α)))
  -- the lifts
  obtain ⟨c, hc'⟩ := hc.exists_pieceArcs hτ hj hpr hγs hreg hint htr hinj
  choose hc₁ hc₂ hc₃ hc₄ hc₅ hc₆ hc₇ hc₈ hc₉ using hc'
  have hηt' : ∀ j j' : ℤ, η (t j) = η (t j') → ∃ k : ℤ, j' = j + k * m := fun j j' e => by
    by_contra hk
    have := hηt j j' hk
    rw [e, sub_self, abs_zero] at this
    linarith
  have hp : IsWebParam n (fun _ : Fin 1 => verticalCurve (𝓡∂ 2) γ η)
      (Fin.elim0 : Fin 0 → _) := by
    refine isWebParam_verticalCurve hγs hη hper hηp hreg hint fun s s' e e' => ?_
    obtain ⟨j, hj'⟩ := hc.exists_mem_Ico s
    obtain ⟨j', hj''⟩ := hc.exists_mem_Ico s'
    rcases hord j j' s (Ico_subset_Icc_self hj') s' (Ico_subset_Icc_self hj'') e with hk | hk | hk
    · exact hk
    all_goals linarith [hk s (Ico_subset_Icc_self hj') s' (Ico_subset_Icc_self hj'')]
  obtain ⟨hWT, Le, hLe⟩ := hc.exists_piecesLifts hn hj hpr hγs hper hint htr hinj hη hηp hηt' hp
    hfr hv hst hc₁ hc₂ hc₅
  have hm : NeZero m := ⟨hc.pos.ne'⟩
  set M : Fin m → Matrix (Fin n) (Fin n) ℂ := fun j => pieceMatrix yF
    (((f (j : ℤ), a (j : ℤ)), y (j : ℤ) (t (j : ℤ)) (a (j : ℤ) + 1)),
      ((f (j : ℤ), b (j : ℤ)), y (j : ℤ) (t ((j : ℤ) + 1)) (b (j : ℤ) + 1))) with hM
  have haff : ∀ j : Fin m, ∀ r ∈ Icc (0 : ℝ) 1,
      affineTime (t (j : ℤ)) (t ((j : ℤ) + 1)) r ∈ Icc (t (j : ℤ)) (t ((j : ℤ) + 1)) :=
    fun j r hr => image_affineTime (hc.strictMono (lt_add_one _)) ▸ mem_image_of_mem _ hr
  -- indices of one period
  have hdist : ∀ (j j' : Fin m) (k : ℤ), (j' : ℤ) = (j : ℤ) + k * m → j' = j := fun j j' k e => by
    have h1 : ((j' : ℤ) % m) = (j : ℤ) % m := by rw [e, Int.add_mul_emod_self_right]
    rw [Int.emod_eq_of_lt (by omega) (by omega), Int.emod_eq_of_lt (by omega) (by omega)] at h1
    exact Fin.ext (by omega)
  -- a point lies on one side of one triangle at most
  have hsidept : ∀ {g g' : F} {i i' : Fin 3} {p q : ℝ} {z : D}, τ.IsSidePoint g i p z →
      τ.IsSidePoint g' i' q z → (g, i) = (g', i') := by
    rintro g g' i i' p q z ⟨x, hx, -, rfl⟩ ⟨x', hx', -, hxx⟩
    refine hsep (?_ : τ.side g i = τ.side g' i')
    by_contra hne
    exact Set.disjoint_left.1 (τ.edgeSet_disjoint hne) (τ.faceMap_mem_edgeSet hx)
      (hxx ▸ τ.faceMap_mem_edgeSet hx')
  -- two crossings at one place of a common side
  have hside : ∀ (j j' : Fin m) (k : ℤ), (j : ℤ) + 1 = (j' : ℤ) + k * m →
      (f (j : ℤ), b (j : ℤ)) ≠ (f (j' : ℤ), a (j' : ℤ)) := fun j j' k e => by
    rw [← hc.f_add_mul (j' : ℤ) k, ← hc.a_add_mul (j' : ℤ) k, ← e]
    exact hc.side_ne _
  have hval : ∀ σ : Fin m → Fin n,
      eval yD (Tr D oD F E₀ τ hτ (StatedSLnSkein.mk oD ℂ ((1 : ℂˣ) ^ n) (Le σ).1)) =
        ∏ j, M j (σ j) (σ (j + 1)) := fun σ => by
    obtain ⟨hUf, hUv, hUs⟩ := hLe σ
    refine (eval_mk_verticalArcs_of_exchange hsep (hTr.isSLnTriangleMap hτ hsep) yD hX
      (hT yD) (fun j => f (j : ℤ)) (fun j => a (j : ℤ)) (fun j => b (j : ℤ))
      (fun j => y (j : ℤ) (t (j : ℤ)) (a (j : ℤ) + 1))
      (fun j => y (j : ℤ) (t ((j : ℤ) + 1)) (b (j : ℤ) + 1)) hc₂ hc₃ hc₄
      (fun j r hr => ?_) hc₆ hc₇ (fun j e => ?_)
      (η := fun j : Fin m => η ∘ affineTime (t (j : ℤ)) (t ((j : ℤ) + 1)))
      (fun j => hη.comp (by unfold affineTime; fun_prop))
      (fun j j' hne r hr r' hr' e => ?_) (fun p q hpq e => ?_)
      (fun j e => σ (bif e then finRotate m j else j)) _ hUf hUv hUs).trans
      (Finset.prod_congr rfl fun j _ => ?_)
    · have hb := hc₅ j r (Ioo_subset_Icc_self hr)
      rw [← (𝓡∂ 2).compl_boundary]
      exact fun hbd => (hb.1 hbd).elim hr.1.ne' hr.2.ne
    · cases e
      exacts [hc₈ j, hc₉ j]
    · have hpe : γ (affineTime (t (j : ℤ)) (t ((j : ℤ) + 1)) r) =
          γ (affineTime (t (j' : ℤ)) (t ((j' : ℤ) + 1)) r') := by
        rw [← (hc₁ j r hr).1, ← (hc₁ j' r' hr').1, e]
      rcases hord j j' _ (haff j r hr) _ (haff j' r' hr') hpe with ⟨k, hk⟩ | hlt | hlt
      · exfalso
        set s := affineTime (t (j : ℤ)) (t ((j : ℤ) + 1)) r with hs
        have h1 : s ∈ Icc (t (j : ℤ)) (t ((j : ℤ) + 1)) := haff j r hr
        have h2 := haff j' r' hr'
        rw [hk] at h2
        have h3 : s ∈ Icc (t ((j' : ℤ) + (-k) * m)) (t ((j' : ℤ) + (-k) * m + 1)) := by
          rw [show (j' : ℤ) + (-k) * m + 1 = (j' : ℤ) + 1 + (-k) * m by ring, hc.t_add_mul,
            hc.t_add_mul]
          push_cast
          exact ⟨by linarith [h2.1], by linarith [h2.2]⟩
        have l1 : (j : ℤ) ≤ (j' : ℤ) + (-k) * m + 1 :=
          hc.strictMono.le_iff_le.1 (h1.1.trans h3.2)
        have l2 : (j' : ℤ) + (-k) * m ≤ (j : ℤ) + 1 :=
          hc.strictMono.le_iff_le.1 (h3.1.trans h1.2)
        rcases (show (j' : ℤ) + (-k) * m = (j : ℤ) ∨ (j' : ℤ) + (-k) * m = (j : ℤ) + 1 ∨
            (j : ℤ) = (j' : ℤ) + (-k) * m + 1 by omega) with q | q | q
        · exact hne (hdist j' j (-k) q.symm)
        · have hs1 : s = t ((j : ℤ) + 1) := le_antisymm h1.2 (q ▸ h3.1)
          have hr1 : r = 1 := by
            have h01 : affineTime (t (j : ℤ)) (t ((j : ℤ) + 1)) r = t ((j : ℤ) + 1) := hs1
            simp only [affineTime] at h01
            have : (r - 1) * (t ((j : ℤ) + 1) - t (j : ℤ)) = 0 := by linarith
            exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right
              (sub_pos.2 (hc.strictMono (lt_add_one _))).ne')
          have hr0 : r' = 0 := by
            have h01 : affineTime (t (j' : ℤ)) (t ((j' : ℤ) + 1)) r' = t (j' : ℤ) := by
              rw [hk, hs1, ← q, hc.t_add_mul]
              push_cast
              ring
            simp only [affineTime] at h01
            have : r' * (t ((j' : ℤ) + 1) - t (j' : ℤ)) = 0 := by linarith
            exact (mul_eq_zero.1 this).resolve_right
              (sub_pos.2 (hc.strictMono (lt_add_one _))).ne'
          subst hr1 hr0
          exact hside j j' (-k) q.symm (hsidept (hc₇ j)
            (e ▸ hc₆ j'))
        · have hs1 : s = t (j : ℤ) := le_antisymm (q ▸ h3.2) h1.1
          have hr1 : r = 0 := by
            have h01 : affineTime (t (j : ℤ)) (t ((j : ℤ) + 1)) r = t (j : ℤ) := hs1
            simp only [affineTime] at h01
            have : r * (t ((j : ℤ) + 1) - t (j : ℤ)) = 0 := by linarith
            exact (mul_eq_zero.1 this).resolve_right
              (sub_pos.2 (hc.strictMono (lt_add_one _))).ne'
          have hr0 : r' = 1 := by
            have h01 : affineTime (t (j' : ℤ)) (t ((j' : ℤ) + 1)) r' = t ((j' : ℤ) + 1) := by
              rw [hk, hs1, q, show (j' : ℤ) + (-k) * m + 1 = (j' : ℤ) + 1 + (-k) * m by ring,
                hc.t_add_mul]
              push_cast
              ring
            simp only [affineTime] at h01
            have : (r' - 1) * (t ((j' : ℤ) + 1) - t (j' : ℤ)) = 0 := by linarith
            exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right
              (sub_pos.2 (hc.strictMono (lt_add_one _))).ne')
          subst hr1 hr0
          exact hside j' j k (by rw [q]; ring) (hsidept (hc₇ j')
            (e ▸ hc₆ j))
      · exact Or.inr fun ρ hρ ρ' hρ' => by
          have := hlt _ (haff j ρ hρ) _ (haff j' ρ' hρ')
          simp only [comp_apply]
          linarith
      · exact Or.inl fun ρ hρ ρ' hρ' => by
          have := hlt _ (haff j ρ hρ) _ (haff j' ρ' hρ')
          simp only [comp_apply]
          linarith
    · intro he
      obtain ⟨j, e₁⟩ := p
      obtain ⟨j', e₂⟩ := q
      have hend : ∀ (i : Fin m) (e : Bool),
          affineTime (t (i : ℤ)) (t ((i : ℤ) + 1)) (endTime e) =
            t ((i : ℤ) + bif e then 1 else 0) := fun i e => by
        cases e <;> simp [affineTime, endTime]
      simp only [comp_apply, hend] at he
      obtain ⟨k, hk⟩ := hηt' _ _ he
      cases e₁ <;> cases e₂ <;> simp only [cond_true, cond_false, add_zero] at hk e
      · exact hpq (by rw [hdist j j' k hk])
      · exact hside j' j k hk e.symm
      · exact hside j j' (-k) (by rw [hk]; ring) e
      · exact hpq (by rw [hdist j j' k (by linarith)])
    · rw [show finRotate m j = j + 1 from by
        obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hc.pos.ne'
        exact finRotate_apply j]
      rfl
  -- the state sum
  have hmk : StatedSLnSkein.mk o ℂ ((1 : ℂˣ) ^ n) W = StatedSLnSkein.mk o ℂ _ W' :=
    StatedSLnSkein.mk_eq_of_isotopic hiso
  rw [hmk, ← hpush, hsum yD W' hWT, ← finsum_set_coe_eq_finsum_mem, ← finsum_comp_equiv Le,
    finsum_eq_sum_of_fintype, Finset.sum_congr rfl fun σ _ => hval σ,
    ← ncard_doublePoints_comp (φ := (φ.toHomeomorph : C(S, S))) φ.injective.injOn, ← hpar,
    ← trace_prod_pieceMatrix,
    ← Matrix.trace_list_prod_ofFn, hL, pieces_range hc.pos, List.map_ofFn]
  congr 3
  funext j
  by_cases hab : a (j : ℤ) = b (j : ℤ)
  · have key := hturn j j.2 hab
    push_cast at key
    ext r s
    simp only [hM, comp_apply, hab, pieceMatrix_turn, key]
  · obtain ⟨left, hleft⟩ : ∃ left, b (j : ℤ) = exitSide (a (j : ℤ)) left := by
      revert hab
      generalize a (j : ℤ) = p, b (j : ℤ) = q
      revert p q
      decide
    ext r s
    simp only [hM, comp_apply, hleft, pieceMatrix_exitSide]

end Skein
