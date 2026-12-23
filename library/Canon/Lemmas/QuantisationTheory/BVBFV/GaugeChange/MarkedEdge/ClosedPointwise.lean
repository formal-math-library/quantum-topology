/-
The face of a product over a collapsing cluster and the other points.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedGraphs.CrossingPair
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.InteriorFaces.Contraction
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.InteriorFaceLimit
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.ClusterFace
import Canon.Lemmas.FieldTheory.BVBFV.Interacting.HiddenGraph

/-!
# The face of a product at one configuration

When the product of the factors is a product of one on the points of the cluster and one on the
other points, its face at a configuration, on a frame of coordinates, is the face of the cluster at
the point of collapse times the product of the others, up to signs of orderings.

## Main results

* `QuantisationTheory.BVBFV.configurationFrame_first`: the frame with the first point apart.
* `QuantisationTheory.BVBFV.exists_tendsto_interiorCluster`: the limit of a cluster alone exists.
* `QuantisationTheory.BVBFV.interiorClusterFace_split`: **the face of a product.**
-/

open Filter Function Module Set MeasureTheory
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

open _root_.BVBFV

/-- Two blocks of vectors exchanged in front of a third. -/
theorem wedgeValue_swap_front {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (l : List (HomForm V)) {p r t : ℕ} (a : Fin p → V) (b : Fin r → V) (f : Fin t → V) :
    wedgeValue l (Fin.append (Fin.append b a ∘ Fin.cast (Nat.add_comm p r)) f) =
      (-1) ^ (p * r) * wedgeValue l (Fin.append (Fin.append a b) f) := by
  simp only [← wedgeForm_apply, ← frameContraction_apply]
  exact apply_append_swap (frameContraction f (wedgeForm (p + r + t) l)) a b

section Frame

variable {n o m : ℕ}
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N]

variable (n o m) in
/-- The coordinates with the first point apart. -/
theorem dimension_first :
    n + 1 + (o * (n + 1) + m * n) = (o + 1) * (n + 1) + m * n := by ring

/-- **The frame with the first point apart**: its vectors, then those of the other points. -/
theorem configurationFrame_first (c x : Fin (o + 1) → M) (e y : Fin m → N) :
    configurationFrame (n := n) c x e y ∘ Fin.cast (dimension_first n o m) =
      Fin.append
        (fun a => (Pi.single 0 (tangentCoordChange (𝓡∂ (n + 1)) (c 0) (x 0) (x 0)
          (EuclideanSpace.single a 1)), 0))
        fun i => (Fin.cons 0 (configurationFrame (n := n) (Fin.tail c) (Fin.tail x) e y i).1,
          (configurationFrame (n := n) (Fin.tail c) (Fin.tail x) e y i).2) := by
  funext r
  induction r using Fin.addCases with
  | left a =>
    have h : coordinateIndex n (o + 1) m (Fin.cast (dimension_first n o m) (Fin.castAdd _ a)) =
        Sum.inl (0, a) := by
      rw [← Equiv.eq_symm_apply]
      exact Fin.ext (by simp [coordinateIndex, finProdFinEquiv])
    simp [configurationFrame, h]
  | right i =>
    obtain ⟨z, rfl⟩ := (coordinateIndex n o m).symm.surjective i
    have h : coordinateIndex n (o + 1) m (Fin.cast (dimension_first n o m)
        (Fin.natAdd (n + 1) ((coordinateIndex n o m).symm z))) =
          z.map (Prod.map Fin.succ id) id := by
      rw [← Equiv.eq_symm_apply]
      refine Fin.ext ?_
      rcases z with ⟨v, a⟩ | ⟨v, a⟩ <;> simp [coordinateIndex, finProdFinEquiv] <;> ring
    rcases z with ⟨v, a⟩ | ⟨v, a⟩
    · simp only [comp_apply, configurationFrame, h, Fin.append_right, Equiv.apply_symm_apply,
        Sum.map_inl, Prod.map, id, Fin.tail]
      refine Prod.ext (funext fun w => ?_) rfl
      refine Fin.cases ?_ (fun w => ?_) w
      · simp [(Fin.succ_ne_zero v).symm]
      · simp [Pi.single_apply]
    · simp only [comp_apply, configurationFrame, h, Fin.append_right, Equiv.apply_symm_apply,
        Sum.map_inr, id]
      exact Prod.ext (funext fun w => Fin.cases rfl (fun _ => rfl) w) rfl

end Frame

section Limit

variable {n k j : ℕ} {P : PolarisedManifold n} {G : GaugeData n P.M P.N}
  {S : List (PointFactor n k 0 P.M P.N)}

/-- **The limit of the product of the factors of a cluster alone** exists at an interior point. -/
theorem exists_tendsto_interiorCluster (σ : Fin (j + 2) ⊕ Fin 0 ≃ Fin k) (hincl : G.incl = P.incl)
    (heta : IsSmoothOnTwoPoints P G.eta) (hS : ∀ f ∈ S, f.IsRegular) (x' : Fin 1 → P.M)
    (hx : (𝓡∂ (n + 1)).IsInteriorPoint (x' 0)) (y : Fin 0 → P.N) {ε : ℝ} (hε : ε * ε = 1)
    {u : ConfigurationVector n j 1} (hu : u ∈ interiorDomain ε)
    (w : Fin ((0 + 1) * (n + 1) + 0 * n) → ConfigurationVector n (0 + 1) 0) :
    ∃ L, Tendsto (fun t => wedgeValue (valueList G S (interiorClusterPoints σ x' ε t u) y)
      (interiorClusterDeriv σ (x' 0) ε t u ∘ Fin.append (fun i => (w i, 0))
        fun i => (0, interiorFrame n j i))) (𝓝[>] 0) (𝓝 L) := by
  set x₀ : Fin k → P.M := fun _ => x' 0
  have hX : (Fin.cons (x' 0) (outerBulk P x₀ σ) : Fin (0 + 1) → P.M) = x' :=
    funext fun i => Fin.cases rfl (fun i => i.elim0) i
  set b := straightBase P x' y with hbdef
  have hbulk : straightBulk P x' b = x' := straightBulk_straightBase P x' y
  have hb : b ∈ straightInterior P x' y := by
    refine ⟨⟨straightBase_mem_region P x' y, fun v => v.elim0, ?_, fun v => v.elim0⟩, fun v => ?_⟩
    · exact fun i i' _ => Subsingleton.elim (α := Fin 1) i i'
    · refine lt_of_le_of_ne (configurationPosition_nonneg (straightBase_mem_region P x' y)
        (Sum.inl v)) fun h0 => ?_
      obtain rfl : v = 0 := Subsingleton.elim (α := Fin 1) v 0
      exact ((𝓡∂ (n + 1)).isInteriorPoint_iff_not_isBoundaryPoint _).1 hx
        ((Manifold.HalfSpace.isBoundaryPoint_iff_extChartAt_apply_zero (x := x' 0) (by simp)).2
          h0.symm)
  have hcol : interiorModelMap σ 0 (b, 0) ∈ straightRegion P x₀ y := by
    refine ⟨fun v => ?_, fun v => v.elim0⟩
    obtain ⟨i | i, rfl⟩ := σ.surjective v
    · simpa [interiorModelMap_fst_inl, hbdef, straightBase, x₀] using
        (extChartAt (𝓡∂ (n + 1)) (x' 0)).map_source (mem_extChartAt_source _)
    · exact i.elim0
  set A : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
    show EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) from
      tangentCoordChange (𝓡∂ (n + 1)) (x' 0) (x' 0) (x' 0)
  have hA : ∀ v, A v = v := fun v => tangentCoordChange_self (mem_extChartAt_source (x' 0))
  have hscale : u ∈ sliceChangeDomain A ε ε := by
    refine ⟨hu, ?_⟩
    show 0 < ε * sliceHeight (relativePositionsMap A (interiorSlice ε u))
    have h1 : sliceHeight (relativePositionsMap A (interiorSlice ε u)) = ε := by
      simp [sliceHeight, relativePositionsMap, hA, interiorSlice, interiorRelative]
    rw [h1, hε]
    exact one_pos
  have h := tendsto_interiorClusterFace_integrand (σ := σ) (x₀ := x₀) (y₀ := y) (z₀ := x' 0)
    (G := G) (S := S) hincl heta (fun i => rfl) rfl hS (b := b) (by rwa [hX]) hcol
    (x := x' 0) (by rw [hX, hbulk]) hε hε hscale w
  rw [hX, hbulk] at h
  have hy : straightBoundary P y b = y := funext fun v => v.elim0
  have htan : ∀ v, straightTangent P x' y b v = v := fun v => by
    refine Prod.ext (funext fun i => ?_) (funext fun i => i.elim0)
    simp only [straightTangent, hbulk]
    exact tangentCoordChange_self (mem_extChartAt_source _)
  have hfr : ⇑(configurationBasis n j 1) = interiorFrame n j :=
    funext fun i => (configurationBasis_apply i).trans (by
      unfold interiorFrame; rcases coordinateIndex n j 1 i with _ | _ <;> rfl)
  simp only [hy, htan, hfr] at h
  exact ⟨_, h⟩

end Limit

section Split

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N]
  {j o K m : ℕ} (σ : Fin (j + 2) ⊕ Fin o ≃ Fin K) (σ₀ : Fin (j + 2) ⊕ Fin 0 ≃ Fin (j + 2))
  (oM : Manifold.Orientation (𝓡∂ (n + 1)) M)
  (F : (Fin K → M) → (Fin m → N) → List (HomForm (ConfigurationVector n K m)))
  (a : (Fin o → M) → (Fin m → N) →
    (Fin (o * (n + 1) + m * n) → ConfigurationVector n o m) → ℝ)
  (B : (Fin (j + 2) → M) → (Fin 0 → N) → List (HomForm (ConfigurationVector n (j + 2) 0)))

/-- **The face of a product** over the cluster and the other points, on a frame of coordinates,
is that of the cluster times the product of the others. -/
theorem interiorClusterFace_split (hσ₀ : ∀ i, σ₀ (Sum.inl i) = i) (y₀ e₀ : Fin 0 → N) (s : ℝ)
    (hF : ∀ (x : Fin K → M) (y : Fin m → N) {L D : ℕ}
      (hD : L = o * (n + 1) + m * n + D) (w : Fin L → ConfigurationVector n K m)
      (w₁ : Fin (o * (n + 1) + m * n) → ConfigurationVector n o m)
      (w₂ : Fin D → ConfigurationVector n (j + 2) 0),
      (∀ r, ((fun i => (w r).1 (σ (Sum.inr i)), (w r).2) : ConfigurationVector n o m) =
        Fin.append w₁ (fun _ => 0) (Fin.cast hD r)) →
      (∀ r, ((fun i => (w r).1 (σ (Sum.inl i)), 0) : ConfigurationVector n (j + 2) 0) =
        Fin.append (fun _ => 0) w₂ (Fin.cast hD r)) →
      wedgeValue (F x y) w = s * (a (fun i => x (σ (Sum.inr i))) y w₁ *
        wedgeValue (B (fun i => x (σ (Sum.inl i))) y₀) w₂))
    (c x' : Fin (o + 1) → M) (e y : Fin m → N)
    (hlim : ∀ ε : ℝ, ε * ε = 1 → ∀ u ∈ interiorDomain ε,
      ∀ w : Fin ((0 + 1) * (n + 1) + 0 * n) → ConfigurationVector n (0 + 1) 0,
      ∃ L, Tendsto (fun t => wedgeValue (B (interiorClusterPoints σ₀ (fun _ : Fin (0 + 1) => x' 0)
          ε t u) y₀)
        (interiorClusterDeriv σ₀ (x' 0) ε t u ∘ Fin.append (fun i => (w i, 0))
          fun i => (0, interiorFrame n j i))) (𝓝[>] 0) (𝓝 L)) :
    interiorClusterFace σ oM F x' y (configurationFrame (n := n) c x' e y) =
      s * ((-1) ^ (n * m + (n + 1) * (o * (n + 1) + m * n)) *
        ((((sortingSign (interiorClusterOrder (n := n) (m := m) σ) : ℤˣ) : ℤ) : ℝ) *
          (((sortingSign (interiorClusterOrder (n := n) (m := 0) σ₀) : ℤˣ) : ℤ) : ℝ))) *
        (interiorClusterFace σ₀ oM B (fun _ : Fin (0 + 1) => x' 0) y₀
            (configurationFrame (n := n) (fun _ : Fin (0 + 1) => c 0)
              (fun _ : Fin (0 + 1) => x' 0) e₀ y₀) *
          a (Fin.tail x') y (configurationFrame (n := n) (Fin.tail c) (Fin.tail x') e y)) := by
  set fr := configurationFrame (n := n) c x' e y
  set fr₀ := configurationFrame (n := n) (fun _ : Fin (0 + 1) => c 0)
    (fun _ : Fin (0 + 1) => x' 0) e₀ y₀
  set fr' := configurationFrame (n := n) (Fin.tail c) (Fin.tail x') e y
  set α := a (Fin.tail x') y fr'
  set κ : ℝ := s * (-1) ^ ((n + 1) * (o * (n + 1) + m * n))
  have hpoint : ∀ ε t u, wedgeValue (F (interiorClusterPoints σ x' ε t u) y)
      (interiorClusterDeriv σ (x' 0) ε t u ∘
        Fin.append (fun i => (fr i, 0)) fun i => (0, interiorFrame n j i)) =
      κ * α * wedgeValue (B (interiorClusterPoints σ₀ (fun _ : Fin (0 + 1) => x' 0) ε t u) y₀)
        (interiorClusterDeriv σ₀ (x' 0) ε t u ∘
          Fin.append (fun i => (fr₀ i, 0)) fun i => (0, interiorFrame n j i)) := by
    intro ε t u
    set D := interiorClusterDeriv (m := m) σ (x' 0) ε t u
    set D₀ := interiorClusterDeriv (m := 0) σ₀ (x' 0) ε t u
    let p : Fin (n + 1) → ConfigurationVector n K m := fun b =>
      D ((Pi.single 0 (tangentCoordChange (𝓡∂ (n + 1)) (c 0) (x' 0) (x' 0)
        (EuclideanSpace.single b 1)), 0), 0)
    let r : Fin (o * (n + 1) + m * n) → ConfigurationVector n K m := fun i =>
      D ((Fin.cons 0 (fr' i).1, (fr' i).2), 0)
    let f : Fin (j * (n + 1) + 1 * n) → ConfigurationVector n K m := fun i =>
      D (0, interiorFrame n j i)
    let p₀ : Fin (n + 1) → ConfigurationVector n (j + 2) 0 := fun b =>
      D₀ ((Pi.single 0 (tangentCoordChange (𝓡∂ (n + 1)) (c 0) (x' 0) (x' 0)
        (EuclideanSpace.single b 1)), 0), 0)
    let f₀ : Fin (j * (n + 1) + 1 * n) → ConfigurationVector n (j + 2) 0 := fun i =>
      D₀ (0, interiorFrame n j i)
    have hfirst := configurationFrame_first (n := n) c x' e y
    have hfirst₀ := configurationFrame_first (n := n) (fun _ : Fin (0 + 1) => c 0)
      (fun _ : Fin (0 + 1) => x' 0) e₀ y₀
    have hN := congrArg (· + (j * (n + 1) + 1 * n)) (dimension_first n o m)
    have hN₀ : n + 1 + (j * (n + 1) + 1 * n) =
        (0 + 1) * (n + 1) + 0 * n + (j * (n + 1) + 1 * n) := by ring
    have hv : (⇑D ∘ Fin.append (fun i => (fr i, 0)) fun i => (0, interiorFrame n j i)) ∘
        Fin.cast hN = Fin.append (Fin.append p r) f := by
      funext i
      induction i using Fin.addCases with
      | left i =>
        rw [comp_apply, comp_apply, show Fin.cast hN (Fin.castAdd _ i) =
          Fin.castAdd _ (Fin.cast (dimension_first n o m) i) from Fin.ext rfl, Fin.append_left,
          Fin.append_left, show fr (Fin.cast (dimension_first n o m) i) = _ from congrFun hfirst i]
        induction i using Fin.addCases <;> simp [p, r, fr', D]
      | right i =>
        rw [comp_apply, comp_apply, show Fin.cast hN (Fin.natAdd _ i) = Fin.natAdd _ i from
          Fin.ext (by simp), Fin.append_right, Fin.append_right]
    have hv₀ : (⇑D₀ ∘ Fin.append (fun i => (fr₀ i, 0)) fun i => (0, interiorFrame n j i)) ∘
        Fin.cast hN₀ = Fin.append p₀ f₀ := by
      funext i
      induction i using Fin.addCases with
      | left i =>
        rw [comp_apply, comp_apply, show Fin.cast hN₀ (Fin.castAdd _ i) = Fin.castAdd _
            (Fin.cast (dimension_first n 0 0) (Fin.castAdd _ i)) from Fin.ext rfl, Fin.append_left,
          Fin.append_left, show fr₀ (Fin.cast (dimension_first n 0 0) _) = _ from congrFun hfirst₀ _,
          Fin.append_left]
      | right i =>
        rw [comp_apply, comp_apply, show Fin.cast hN₀ (Fin.natAdd _ i) = Fin.natAdd _ i from
          Fin.ext (by simp), Fin.append_right, Fin.append_right]
    rw [wedgeValue_congr_cast _ hN, hv, wedgeValue_congr_cast _ hN₀, hv₀]
    have hswap := wedgeValue_swap_front (F (interiorClusterPoints σ x' ε t u) y) p r f
    have hsq : ∀ e : ℕ, ((-1 : ℝ) ^ e) * (-1) ^ e = 1 := fun e => by
      rw [← pow_add, Even.neg_one_pow ⟨e, rfl⟩]
    rw [← one_mul (wedgeValue _ (Fin.append (Fin.append p r) f)),
      ← hsq ((n + 1) * (o * (n + 1) + m * n)), mul_assoc, ← hswap]
    have hD : n + 1 + (o * (n + 1) + m * n) + (j * (n + 1) + 1 * n) =
        o * (n + 1) + m * n + (n + 1 + (j * (n + 1) + 1 * n)) := by ring
    have hinner : ∀ z : ConfigurationVector n (o + 1) m × ConfigurationVector n j 1,
        ((fun i => (D z).1 (σ (Sum.inl i)), 0) : ConfigurationVector n (j + 2) 0) =
          D₀ ((fun _ => z.1.1 0, 0), z.2) := fun z => by
      refine Prod.ext (funext fun i => ?_) (Subsingleton.elim _ _)
      conv_rhs => rw [← hσ₀ i]
      simp [D, D₀, interiorClusterDeriv]
      rfl
    have houter : ∀ z : ConfigurationVector n (o + 1) m × ConfigurationVector n j 1,
        ((fun i => (D z).1 (σ (Sum.inr i)), (D z).2) : ConfigurationVector n o m) =
          (Fin.tail z.1.1, z.1.2) := fun z => by
      refine Prod.ext (funext fun i => ?_) ?_ <;> simp [D, interiorClusterDeriv, Fin.tail]
    rw [hF _ y hD _ fr' (Fin.append p₀ f₀) ?_ ?_]
    · have hp : (fun i => interiorClusterPoints σ x' ε t u (σ (Sum.inl i))) =
          interiorClusterPoints σ₀ (fun _ : Fin (0 + 1) => x' 0) ε t u := funext fun i => by
        conv_rhs => rw [← hσ₀ i]
        simp [interiorClusterPoints]
      have hp' : (fun i => interiorClusterPoints σ x' ε t u (σ (Sum.inr i))) = Fin.tail x' :=
        funext fun i => by simp [interiorClusterPoints]
      rw [hp, hp']
      simp only [κ, α]
      ring
    · intro i
      induction i using Fin.addCases with
      | left i =>
        obtain ⟨i, rfl⟩ := (finCongr (Nat.add_comm (o * (n + 1) + m * n) (n + 1))).surjective i
        induction i using Fin.addCases with
        | left i =>
          have h1 : Fin.cast hD (Fin.castAdd _
              (Fin.cast (Nat.add_comm _ _) (Fin.castAdd _ i))) =
              Fin.castAdd _ i := Fin.ext rfl
          simp only [h1, Fin.append_left, comp_apply, finCongr_apply, Fin.cast_cast,
            Fin.cast_eq_self, r, houter]
          simp
        | right i =>
          have h1 : Fin.cast hD (Fin.castAdd _
              (Fin.cast (Nat.add_comm _ _) (Fin.natAdd _ i))) =
              Fin.natAdd _ (Fin.castAdd _ i) := Fin.ext rfl
          simp only [h1, Fin.append_left, Fin.append_right, comp_apply, finCongr_apply,
            Fin.cast_cast, Fin.cast_eq_self, p, houter]
          exact Prod.ext (funext fun v => by simp [Fin.tail, Fin.succ_ne_zero]) rfl
      | right i =>
        have h1 : Fin.cast hD (Fin.natAdd _ i) = Fin.natAdd _ (Fin.natAdd _ i) :=
          Fin.ext (by simp; ring)
        simp only [h1, Fin.append_right, f, houter]
        exact Prod.ext (funext fun v => rfl) rfl
    · intro i
      induction i using Fin.addCases with
      | left i =>
        obtain ⟨i, rfl⟩ := (finCongr (Nat.add_comm (o * (n + 1) + m * n) (n + 1))).surjective i
        induction i using Fin.addCases with
        | left i =>
          have h1 : Fin.cast hD (Fin.castAdd _
              (Fin.cast (Nat.add_comm _ _) (Fin.castAdd _ i))) =
              Fin.castAdd _ i := Fin.ext rfl
          simp only [h1, Fin.append_left, comp_apply, finCongr_apply, Fin.cast_cast,
            Fin.cast_eq_self, r, hinner, Fin.cons_zero]
          exact map_zero D₀
        | right i =>
          have h1 : Fin.cast hD (Fin.castAdd _
              (Fin.cast (Nat.add_comm _ _) (Fin.natAdd _ i))) =
              Fin.natAdd _ (Fin.castAdd _ i) := Fin.ext rfl
          simp only [h1, Fin.append_left, Fin.append_right, comp_apply, finCongr_apply,
            Fin.cast_cast, Fin.cast_eq_self, p, p₀, hinner]
          refine congrArg (fun z => D₀ ((z, 0), 0)) (funext fun v => ?_)
          obtain rfl : v = 0 := Subsingleton.elim (α := Fin 1) v 0
          simp
      | right i =>
        have h1 : Fin.cast hD (Fin.natAdd _ i) = Fin.natAdd _ (Fin.natAdd _ i) :=
          Fin.ext (by simp; ring)
        simp only [h1, Fin.append_right, f, f₀, hinner]
        rfl
  have hpart : ∀ ε : ℝ, ε * ε = 1 →
      ∫ u in interiorDomain (n := n) (j := j) ε, limUnder (𝓝[>] 0) (fun t =>
          wedgeValue (F (interiorClusterPoints σ x' ε t u) y)
            (interiorClusterDeriv σ (x' 0) ε t u ∘
              Fin.append (fun i => (fr i, 0)) fun i => (0, interiorFrame n j i))) =
        κ * α * ∫ u in interiorDomain (n := n) (j := j) ε, limUnder (𝓝[>] 0) (fun t =>
          wedgeValue (B (interiorClusterPoints σ₀ (fun _ : Fin (0 + 1) => x' 0) ε t u) y₀)
            (interiorClusterDeriv σ₀ (x' 0) ε t u ∘
              Fin.append (fun i => (fr₀ i, 0)) fun i => (0, interiorFrame n j i))) := fun ε hε => by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun (isOpen_interiorSliceDomain ε).measurableSet fun u hu => ?_
    obtain ⟨L, hL⟩ := hlim ε hε u hu fr₀
    rw [hL.limUnder_eq]
    exact ((hL.const_mul (κ * α)).congr fun t => (hpoint ε t u).symm).limUnder_eq
  have h1 := hpart 1 (one_mul 1)
  have h2 := hpart (-1) (by norm_num)
  obtain ⟨I, hI⟩ : ∃ I : ℝ → ℝ, ∀ ε, ∫ u in interiorDomain (n := n) (j := j) ε,
      limUnder (𝓝[>] 0) (fun t =>
        wedgeValue (B (interiorClusterPoints σ₀ (fun _ : Fin (0 + 1) => x' 0) ε t u) y₀)
          (interiorClusterDeriv σ₀ (x' 0) ε t u ∘
            Fin.append (fun i => (fr₀ i, 0)) fun i => (0, interiorFrame n j i))) = I ε :=
    ⟨_, fun _ => rfl⟩
  simp only [interiorClusterFace]
  erw [h1, h2, hI, hI]
  simp only [κ, pow_add, Nat.mul_zero, pow_one, pow_zero]
  have hsq := signValue_mul_self (sortingSign (interiorClusterOrder (n := n) (m := 0) σ₀))
  simp only [signValue] at hsq
  linear_combination (s * (-1) ^ (n * m) * (-1) ^ ((n + 1) * (o * (n + 1) + m * n)) *
    (((sortingSign (interiorClusterOrder (n := n) (m := m) σ) : ℤˣ) : ℤ) : ℝ) * α *
    Manifold.frameSign (oM.toFun (x' 0))
      (fun a => (EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin a) 1 :
        EuclideanSpace ℝ (Fin (n + 1)))) ^ (j + 1) *
    (I 1 - I (-1))) * hsq

end Split

end QuantisationTheory.BVBFV
