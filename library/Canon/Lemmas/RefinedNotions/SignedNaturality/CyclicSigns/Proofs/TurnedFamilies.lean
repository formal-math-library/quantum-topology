/-
The signed triangles of regular families with the vertices permuted.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.ContinuedSigns.Proofs.ChosenCorners
import Canon.Lemmas.RefinedNotions.SignedNaturality.CyclicSigns.Proofs.MovedSigns
import Canon.Lemmas.RefinedNotions.SignedNaturality.HatCounts.TurnedCharacters
import Canon.Lemmas.FurtherProofs.FloerNaturality.CornerChange.Proofs.CyclicCounts

/-!
# Signed triangles in the cyclic order

A regular family for three families of circles gives one for the families in the cyclic order, with
the reversed paths at two of the vertices.  Up to signs of the corners at these vertices it has the
same absolute numbers of triangles that miss the basepoint.

## Main results

* `RefinedNotions.SignedNaturality.AreTurnSigns.exists_isRegularFamily`: **the family in the cyclic
  order**, at corners with bounded classes.
-/

open Set Function Filter Metric HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality
open FarFloer.Signs (isTamedPath_of_isPath)
open FloerAnalysis.Orientation (IsTamedPath)
open FurtherProofs.FloerNaturality
open scoped Manifold ENNReal ContDiff Topology

noncomputable section

namespace RefinedNotions.SignedNaturality

variable {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D) {i j l : Fin N}

section Turns

variable {hc : AreCrossing ![D.curve i, D.curve j, D.curve l]}
  {hc' : AreCrossing ![D.curve l, D.curve i, D.curve j]}
  {ε ε' : SymmetricProductSpace D.Surface D.d → ℤˣ} (hε : AreTurnSigns Δ hc hc' ε ε')
  (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l) [Subsingleton (Fin D.k)] (m : Fin D.k) {p : ℝ≥0∞}
  [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤) {J : Fin N → Fin N → D.PathOn}
  (hab : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (J i j))
  (hbc : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (J j l))
  (hac : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (J i l))
  {A : Set (D.Generator i j)} {B : Set (D.Generator j l)} {C : Set (D.Generator i l)}
  (hA : HasPositiveIndexOn D (J i j) A) (hB : HasPositiveIndexOn D (J j l) B)
  (hC : HasPositiveIndexOn D (J i l) C)
  {E : Set (D.Generator i j × D.Generator j l × D.Generator i l)} (hE : E ⊆ A ×ˢ B ×ˢ C) {M : ℕ}
  (hM : ∀ c ∈ E, ∀ ψ : D.TriClass c.1 c.2.1 c.2.2,
    IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) ψ 0 →
    IsTriangleMultiplicity (D.w m) ψ 0 →
    (∀ z ∈ Δ.marked, ∀ k, IsTriangleMultiplicity z ψ k → 0 ≤ k) →
    ∀ z ∈ Δ.marked, ∀ k, IsTriangleMultiplicity z ψ k → k ≤ (M : ℤ))
  {K : D.FamilyOn} (hK : Δ.IsRegularFamily p J i j l K)

include hε hij hjl hil hp hp' hab hbc hac hA hB hC hE hM hK

/-- **The signed triangles in the cyclic order.**  On a diagram with one basepoint let non-constant
discs of the paths at the vertices have positive index on the sets `A`, `B`, `C` of generators, and
let the classes of index zero at the corners in `E` that avoid the basepoint and are nowhere
negative be bounded.  Then a regular family for three families of circles gives one for the cyclic
order.  Up to a sign of each point at the two vertices where the order changes, both have the same
twisted absolute numbers of triangles at these corners that avoid the basepoint. -/
theorem AreTurnSigns.exists_isRegularFamily :
    ∃ L, Δ.IsRegularFamily p (turnPaths J l) l i j L ∧
      ∀ (W : C(D.Surface, Circle)) (Z : Set (Fin D.d → Circle → D.Surface)), ∀ c ∈ E,
        ((absoluteRule _ _).twist (classTwist W Z)).triangles m L (swapGenerator c.2.2) c.1
            (swapGenerator c.2.1) =
          ε c.2.2.1 * ε' c.2.1.1 *
            ((absoluteRule _ _).twist (classTwist W Z)).triangles m K c.1 c.2.1 c.2.2 := by
  have hex : AreCrossing ![D.curve i, D.curve j, D.curve l] ∧
      ∃ J, IsTamedPath (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j)) J :=
    ⟨hc, J i j, isTamedPath_of_isPath (A := Δ.pairData i j hij) hab⟩
  have hca := isNearlySymmetricPathFor_reverse Δ hac
  have hcb := isNearlySymmetricPathFor_reverse Δ hbc
  have hex' : AreCrossing ![D.curve l, D.curve i, D.curve j] ∧
      ∃ J, IsTamedPath (torus (range ∘ D.curve l)) (torus (range ∘ D.curve i)) J :=
    ⟨hc', _, isTamedPath_of_isPath (A := Δ.pairData l i hil.symm) hca⟩
  set o := triangleOrientation hex.1 hex.2.choose_spec hex.2.choose hex.2.choose
  set o' := triangleOrientation hex'.1 hex'.2.choose_spec hex'.2.choose hex'.2.choose
  obtain ⟨hreg, R, hR, hfam⟩ := hK
  have h0 : ∀ x ∈ A, ∀ y ∈ B, ∀ v ∈ C, ∀ ψ : D.TriClass x y v,
      (∀ z ∈ Δ.marked, ∀ k, IsTriangleMultiplicity z ψ k → k ≤ (M : ℤ)) →
      ∀ u ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K ψ, ∀ μ,
        IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) ψ μ →
        0 ≤ μ ∧ (μ = 0 → IsRegularTriangle p K (torus (range ∘ D.curve i))
          (torus (range ∘ D.curve j)) (torus (range ∘ D.curve l)) x.1 y.1 v.1 u) :=
    fun x _ y _ v _ ψ _ u hu μ hμ => ⟨Δ.index_nonneg_of_mem (J := ⟨K, hfam⟩) hij hjl hil hab hbc hac
      (Δ.hasTriangleFredholmIndex hij hjl hil hab hbc hac hp hp' R) hμ hreg hu,
      fun _ => hreg x.1 y.1 v.1 ψ u hu⟩
  set F := fun T => moveEnds T (vertexPaths (J i j) (J j l) (J i l)) K
  -- the triangles continue to the families with moved coordinates, with the signs of the corners
  have hbij : ∀ c : E, ∀ᶠ T in atTop, ∀ ψ ∈ {ψ : D.TriClass c.1.1 c.1.2.1 c.1.2.2 |
      (∀ z ∈ Δ.marked, ∀ k, IsTriangleMultiplicity z ψ k → k ≤ (M : ℤ)) ∧
        IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) ψ 0},
      ∃ e, BijOn e (triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K ψ)
          (triangleModuli 𝓘(ℝ, Fin D.d → ℂ) (F T) ψ) ∧
        ∀ u ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K ψ, o'.triangleSign (x := swapGenerator c.1.2.2)
            (y := c.1.1) (v := swapGenerator c.1.2.1) (rotateFamily (F T)) (rotateClass ψ)
            (rotateTriangle (e u)) =
          ε c.1.2.2.1 * ε' c.1.2.1.1 *
            o.triangleSign (x := c.1.1) (y := c.1.2.1) (v := c.1.2.2) K ψ u := by
    rintro ⟨⟨x, y, v⟩, hcE⟩
    obtain ⟨hx, hy, hv⟩ := hE hcE
    refine eventually_exists_bijOn_triangleModuli Δ hij
      (s := fun T ψ u => o'.triangleSign (x := swapGenerator v) (y := x)
        (v := swapGenerator y) (rotateFamily (F T)) (rotateClass ψ) (rotateTriangle u))
      (s₀ := fun ψ u => ε v.1 * ε' y.1 * o.triangleSign (x := x) (y := y) (v := v) K ψ u)
      (fun ψ hψ => finite_triangleModuli_of_le Δ hij hjl hil (J₀ := ![J i j, J j l, J i l])
        (by simp [Fin.forall_fin_succ, hab, hbc, hac]) m hp hp' hA hB hC hfam h0 hx hy hv hψ.1 hψ.2)
      (fun ψ hψ u₀ hu₀ => ?_) fun φ ψ u hφ hψ => ?_
    · have hr := hreg x.1 y.1 v.1 ψ u₀ hu₀
      obtain ⟨O, hO, u, hu, hev⟩ := exists_tendsto_moveEnds Δ hab hbc hac hfam hR hij hjl hil hp hp'
        hψ.2 hu₀ hr
      refine ⟨O, hO, u, hu, ?_⟩
      filter_upwards [hev, hε hab hbc hac hfam hR hp hp' hψ.2 hu₀ hr hu (hev.mono fun T h => h.1)
        hex.2.choose_spec hex'.2.choose_spec] with T h h'
      exact ⟨h.1, h', h.2.2⟩
    · obtain ⟨θ, hθ, c, hc, hcM, -, U, hU, ht⟩ := exists_subseq_tendsto_moveEnds Δ hab hbc hac hfam
        hR hij hjl hil m hA hB hC (M := M)
        (fun x hx y hy v hv ψ ⟨u, hu⟩ hle μ hμ => (h0 x hx y hy v hv ψ hle u hu μ hμ).1) hφ hx hy hv
        (fun n => ⟨0, le_rfl, (hψ n).1.2⟩) (fun n => (hψ n).1.1) fun n => (hψ n).2
      exact ⟨θ, hθ, c, ⟨hcM, hc⟩, U, hU, ht⟩
  have : Finite (D.Generator i j) := (D.pair i j hij).finite_generator
  have : Finite (D.Generator j l) := (D.pair j l hjl).finite_generator
  have : Finite (D.Generator i l) := (D.pair i l hil).finite_generator
  obtain ⟨T, ⟨hT, hrig⟩, hRT⟩ := (((eventually_all.2 hbij).and (eventually_moveEnds_rigid Δ hab hbc
    hac hfam hR hij hjl hil m hA hB hC hp hp' h0)).and (eventually_gt_atTop R)).exists
  have hfam' := isTriangleFamily_rotateFamily_moveEnds Δ hab hbc hac hfam hR hRT
  have hsq : ∀ z ∈ ball (0 : ℂ) 1, ∀ (q : SymmetricProductSpace D.Surface D.d)
      (w : TangentSpace 𝓘(ℝ, Fin D.d → ℂ) q), F T z q (F T z q w) = -w := fun z hz =>
    (isNearlySymmetric_moveEnds Δ hfam hR hRT.le (mem_puncturedTriangle_of_mem_ball hz)).1.1 0
      (left_mem_Icc.2 zero_le_one)
  have hidx : ∀ {x : D.Generator i j} {y : D.Generator j l} {v : D.Generator i l}
      {ψ : D.TriClass x y v} {μ : ℤ},
      IsTriangleIndex (range ∘ D.curve l) (range ∘ D.curve i) (range ∘ D.curve j) (rotateClass ψ)
          μ ↔
        IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) ψ μ :=
    isTriangleIndex_rotateClass_iff (D.isCurveFamily_curve i) (D.isCurveFamily_curve j)
      (D.isCurveFamily_curve l) (D.transverse i j hij) (D.transverse i l hil) (D.transverse j l hjl)
  have hrig' : ∀ {x : D.Generator i j} {y : D.Generator j l} {v : D.Generator i l}, x ∈ A → y ∈ B →
      v ∈ C → ∀ ψ' : D.TriClass (swapGenerator v) x (swapGenerator y),
      (∀ z ∈ Δ.marked, ∀ k, IsTriangleMultiplicity z ψ' k → k ≤ (M : ℤ)) →
      ∀ u ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) (rotateFamily (F T)) ψ', ∀ μ,
        IsTriangleIndex (range ∘ D.curve l) (range ∘ D.curve i) (range ∘ D.curve j) ψ' μ →
        0 ≤ μ ∧ (μ = 0 → IsRegularTriangle p (rotateFamily (F T)) (torus (range ∘ D.curve l))
          (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j)) v.1 x.1 y.1 u) :=
    fun {x y v} hx hy hv ψ' hψ' u hu μ hμ => by
      obtain ⟨ψ, rfl⟩ := bijective_rotateClass.2 ψ'
      obtain ⟨w, rfl⟩ := rotateTriangle.surjective u
      have hw := (rotateTriangle_mem_triangleModuli_iff hsq).1 hu
      obtain ⟨hnn, hreg⟩ := (hrig x hx y hy v hv ψ fun z hz k hk => hψ' z hz k
        (isTriangleMultiplicity_rotateClass_iff.2 hk)).1 w hw μ (hidx.1 hμ)
      exact ⟨hnn, fun h => isRegularTriangle_rotate_moveEnds Δ hij hjl hil hab hbc hac hfam hR hRT
        hp hp' hw (hreg h)⟩
  obtain ⟨O, hO, hnear⟩ := exists_nhds_generic_haveSameTriangles o'
    (E := {c | (c.2.1, swapGenerator c.2.2, swapGenerator c.1) ∈ E}) Δ hil.symm hij hjl.symm
    (J₀ := ![fun s => J i l (1 - s), J i j, fun s => J j l (1 - s)])
    (by simp only [Fin.forall_fin_succ]
        exact ⟨hca, hab, hcb, fun k => k.elim0⟩) m hp hp'
    (hasPositiveIndexOn_reverse hil hC) hA (hasPositiveIndexOn_reverse hjl hB) hfam' (M := M)
    (fun v hv x hx y hy ψ' hψ' u hu μ hμ => (hrig' hx hy hv ψ' hψ' u hu μ hμ).1)
    (fun c hcE => ⟨(hE hcE).2.2, (hE hcE).1, (hE hcE).2.1⟩)
    (fun c hcE ψ' hψ' hμ u hu =>
      (hrig' (hE hcE).1 (hE hcE).2.1 (hE hcE).2.2 ψ' hψ' u hu 0 hμ).2 rfl)
    (fun c hcE ψ' hψ' hn h0 => by
      obtain ⟨ψ, rfl⟩ := bijective_rotateClass.2 ψ'
      exact fun z hz k hk => hM _ hcE ψ (hidx.1 hψ') (isTriangleMultiplicity_rotateClass_iff.1 hn)
        (fun z hz k hk => h0 z hz k (isTriangleMultiplicity_rotateClass_iff.2 hk)) z hz k
        (isTriangleMultiplicity_rotateClass_iff.1 hk)) (by linarith)
  have hgen := holdsForGenericTriangleFamily_isRegularFamily (Δ := Δ) (J := turnPaths J l) hil.symm
    hij hjl.symm hp hp' (by rw [turnPaths_self]; exact hca) (by rwa [turnPaths_of_ne J hil])
    (by rw [turnPaths_self]; exact hcb)
  rw [turnPaths_self, turnPaths_self, turnPaths_of_ne J hil] at hgen
  obtain ⟨L, hL, -, hcount⟩ := hnear _ (by simp only [Fin.forall_fin_succ]
                                           exact ⟨hca, hab, hcb, fun k => k.elim0⟩)
    (fun k => mem_of_mem_nhds (hO k)) _ hgen
  refine ⟨L, hL, fun W Z c hcE => ?_⟩
  obtain ⟨x, y, v⟩ := c
  have e₀ : ((absoluteRule D.Surface D.d).twist (classTwist W Z)).triangles m K x y v =
      ∑ᶠ t : {t : Weighted.Triangle (D.curve i) (D.curve j) (D.curve l) K x y v //
          IsTriangleMultiplicity (D.w m) t.1.1 0},
        (classTwist W Z).triangle (x := x) (y := y) (v := v) t.1.1.1 *
          o.triangleSign (x := x) (y := y) (v := v) K t.1.1.1 t.1.2.1 :=
    finsum_congr fun t => congrArg (_ * ·) (dif_pos hex)
  rw [e₀, ← smul_eq_mul, smul_finsum]
  refine (finsum_congr fun t => congrArg (_ * ·) (dif_pos hex')).trans
    (finsum_rigidTriangles_eq_of_bijective (F₀ := K) (F := L) (x := x) (y := y) (v := v)
      (x' := swapGenerator v) (y' := x) (v' := swapGenerator y) bijective_rotateClass
      (fun ψ => hidx) (P := fun ψ => IsTriangleMultiplicity (D.w m) ψ 0)
      (P' := fun ψ => IsTriangleMultiplicity (D.w m) ψ 0)
      (fun ψ => isTriangleMultiplicity_rotateClass_iff)
      (s := fun ψ u => (classTwist W Z).triangle (x := swapGenerator v) (y := x)
        (v := swapGenerator y) ψ * o'.triangleSign (x := swapGenerator v) (y := x)
          (v := swapGenerator y) L ψ u)
      (s₀ := fun ψ u => (ε v.1 * ε' y.1 : ℤ) • ((classTwist W Z).triangle (x := x) (y := y) (v := v)
        ψ * o.triangleSign (x := x) (y := y) (v := v) K ψ u)) fun ψ hψ hn => ?_)
  by_cases hM' : ∀ z ∈ Δ.marked, ∀ k, IsTriangleMultiplicity z ψ k → k ≤ (M : ℤ)
  · obtain ⟨e, he, hs⟩ := hT ⟨(x, y, v), hcE⟩ ψ ⟨hM', hψ⟩
    obtain ⟨e', he', hs'⟩ := hcount (swapGenerator v, x, swapGenerator y) hcE (rotateClass ψ)
      (hidx.2 hψ) (isTriangleMultiplicity_rotateClass_iff.2 hn)
    have hrot : BijOn rotateTriangle (triangleModuli 𝓘(ℝ, Fin D.d → ℂ) (F T) ψ)
        (triangleModuli 𝓘(ℝ, Fin D.d → ℂ) (rotateFamily (F T)) (rotateClass ψ)) :=
      ⟨fun u hu => (rotateTriangle_mem_triangleModuli_iff hsq).2 hu, rotateTriangle.injective.injOn,
        fun u hu => by
          obtain ⟨w, rfl⟩ := rotateTriangle.surjective u
          exact ⟨w, (rotateTriangle_mem_triangleModuli_iff hsq).1 hu, rfl⟩⟩
    refine ⟨e' ∘ rotateTriangle ∘ e, he'.comp (hrot.comp he), fun u hu => ?_⟩
    simp only [comp_apply]
    rw [hs' _ (hrot.mapsTo (he.mapsTo hu)), hs u hu, triangle_classTwist_rotateClass]
    exact mul_left_comm _ _ _
  · have h₁ : triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K ψ = ∅ := eq_empty_iff_forall_notMem.2 fun u hu =>
      hM' (hM _ hcE ψ hψ hn (Δ.multiplicity_nonneg_of_trianglePoint hfam ψ ⟨⟨u, hu⟩⟩))
    obtain ⟨-, R', -, hL'⟩ := hL
    have h₂ : triangleModuli 𝓘(ℝ, Fin D.d → ℂ) L (rotateClass ψ) = ∅ :=
      eq_empty_iff_forall_notMem.2 fun u hu => hM' (hM _ hcE ψ hψ hn
        fun z hz k hk => Δ.multiplicity_nonneg_of_trianglePoint hL' (x := swapGenerator v) (y := x)
          (v := swapGenerator y) (rotateClass ψ) ⟨⟨u, hu⟩⟩ z hz k
          (isTriangleMultiplicity_rotateClass_iff.2 hk))
    rw [h₁, h₂]
    exact ⟨id, bijOn_id ∅, fun _ hu => hu.elim⟩

/-- **The signed triangles in the cyclic order, twice.**  So it is for the order that begins with
the second family. -/
theorem AreTurnSigns.exists_isRegularFamily_twice
    {hc'' : AreCrossing ![D.curve j, D.curve l, D.curve i]}
    {δ δ' : SymmetricProductSpace D.Surface D.d → ℤˣ} (hδ : AreTurnSigns Δ hc' hc'' δ δ') :
    ∃ L, Δ.IsRegularFamily p (turnPaths (turnPaths J l) j) j l i L ∧
      ∀ (W : C(D.Surface, Circle)) (Z : Set (Fin D.d → Circle → D.Surface)), ∀ c ∈ E,
        ((absoluteRule _ _).twist (classTwist W Z)).triangles m L c.2.1 (swapGenerator c.2.2)
            (swapGenerator c.1) =
          δ c.2.1.1 * δ' c.1.1 * (ε c.2.2.1 * ε' c.2.1.1) *
            ((absoluteRule _ _).twist (classTwist W Z)).triangles m K c.1 c.2.1 c.2.2 := by
  obtain ⟨L, hL, h⟩ := hε.exists_isRegularFamily Δ hij hjl hil m hp hp' hab hbc hac hA hB hC hE hM
    hK
  have hidx : ∀ {x : D.Generator i j} {y : D.Generator j l} {v : D.Generator i l}
      {ψ : D.TriClass x y v} {μ : ℤ},
      IsTriangleIndex (range ∘ D.curve l) (range ∘ D.curve i) (range ∘ D.curve j) (rotateClass ψ)
          μ ↔
        IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) ψ μ :=
    isTriangleIndex_rotateClass_iff (D.isCurveFamily_curve i) (D.isCurveFamily_curve j)
      (D.isCurveFamily_curve l) (D.transverse i j hij) (D.transverse i l hil) (D.transverse j l hjl)
  obtain ⟨L', hL', h'⟩ := hδ.exists_isRegularFamily Δ hil.symm hij hjl.symm m hp hp'
    (J := turnPaths J l) (by rw [turnPaths_self]; exact isNearlySymmetricPathFor_reverse Δ hac)
    (by rwa [turnPaths_of_ne J hil])
    (by rw [turnPaths_self]; exact isNearlySymmetricPathFor_reverse Δ hbc)
    (by rw [turnPaths_self]; exact hasPositiveIndexOn_reverse hil hC)
    (by rwa [turnPaths_of_ne J hil])
    (by rw [turnPaths_self]; exact hasPositiveIndexOn_reverse hjl hB)
    (E := {c | (c.2.1, swapGenerator c.2.2, swapGenerator c.1) ∈ E})
    (fun c hc => ⟨(hE hc).2.2, (hE hc).1, (hE hc).2.1⟩) (M := M)
    (fun c hcE ψ' hψ' hn h0 z hz k hk => by
      obtain ⟨ψ, rfl⟩ := bijective_rotateClass.2 ψ'
      exact hM _ hcE ψ (hidx.1 hψ') (isTriangleMultiplicity_rotateClass_iff.1 hn)
        (fun z hz k hk => h0 z hz k (isTriangleMultiplicity_rotateClass_iff.2 hk)) z hz k
        (isTriangleMultiplicity_rotateClass_iff.1 hk)) hL
  refine ⟨L', hL', fun W Z c hc => ?_⟩
  exact (h' W Z (swapGenerator c.2.2, c.1, swapGenerator c.2.1) hc).trans
    ((congrArg _ (h W Z c hc)).trans (mul_assoc _ _ _).symm)

end Turns

end RefinedNotions.SignedNaturality
