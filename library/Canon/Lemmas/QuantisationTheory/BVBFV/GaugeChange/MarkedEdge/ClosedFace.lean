/-
The face of a closed cluster with the mark inside.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Interacting.Variation.GraphWeight
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.OperatorSide.Weights
import Canon.Lemmas.QuantisationTheory.BVBFV.DisjointUnion.UnitsSplitSign
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.MarkedEdge.ClosedIntegral
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.MarkedEdge.ClosedPointwise
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.MarkedEdge.ClosedSplit

/-!
# The face of a closed cluster with the mark inside

The face at the collapse of a closed cluster, with the mark on an edge of the cluster, is the face
of the cluster alone, all points of which collapse, times the integral of the graph of the other
vertices.  No sign is left.

## Main definitions

* `QuantisationTheory.BVBFV.topStratum`: all points collapse.

## Main results

* `QuantisationTheory.BVBFV.sortingSign_interiorClusterOrder`: the sign of the order of a face.
* `QuantisationTheory.BVBFV.markedFaceValue_splitGraph`: **the product.**

This file contains lemmas and auxiliary definitions only.
-/

open Filter Function Module Set MeasureTheory
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

open _root_.BVBFV _root_.QuantisationTheory.BVBFV.Union

/-- All points collapse. -/
def topStratum (j : ℕ) : InteriorStratum (j + 2) :=
  ⟨Finset.univ, by simp⟩

/-- The points of the whole stratum in their order. -/
theorem topStratum_points (j : ℕ) (i : Fin ((topStratum j).1.card - 2 + 2)) :
    (topStratum j).points (Sum.inl i) = Fin.cast (by simp [topStratum]) i := by
  rw [InteriorStratum.points, finSumEquivOfFinset_inl]
  exact (congrFun (Finset.orderEmbOfFin_unique
    (f := Fin.cast (show (topStratum j).1.card - 2 + 2 = j + 2 by simp [topStratum])) _
    (fun i => Finset.mem_univ _) fun a b h => h) i).symm

section Sign

variable {n j o k m : ℕ} (σ : Fin (j + 2) ⊕ Fin o ≃ Fin k)

/-- **The sign of the order of a face**: that of the other points followed by those of the
cluster, up to the exchange of the first two. -/
theorem sortingSign_interiorClusterOrder :
    sortingSign (interiorClusterOrder (n := n) (m := m) σ) =
      ((n : ℤ) + 1).negOnePow * sortingSign (keyed (pointDimension n) pointKey
        ((((List.finRange o).map fun i => Sum.inl (σ (Sum.inr i))) ++
          (List.finRange m).map Sum.inr ++
          (List.finRange (j + 2)).map fun i => Sum.inl (σ (Sum.inl i))) :
            List (Fin k ⊕ Fin m))) := by
  set a : ℤ × ℕ := ((n : ℤ) + 1, (σ (Sum.inl 0)).1)
  set b : ℤ × ℕ := ((n : ℤ) + 1, (σ (Sum.inl 1)).1)
  set X : List (ℤ × ℕ) := ((List.finRange o).map fun i => ((n : ℤ) + 1, (σ (Sum.inr i)).1)) ++
    (List.finRange m).map fun i => ((n : ℤ), k + i.1)
  set R : List (ℤ × ℕ) :=
    (List.finRange j).map fun i => ((n : ℤ) + 1, (σ (Sum.inl i.succ.succ)).1)
  have hne : ∀ {p q : Fin (j + 2) ⊕ Fin o}, p ≠ q → (σ p).1 ≠ (σ q).1 := fun h h' =>
    h (σ.injective (Fin.ext h'))
  have hX : ∀ x ∈ [a, b], ∀ y ∈ X, y.2 ≠ x.2 := fun x hx y hy => by
    simp only [X, List.mem_append, List.mem_map] at hy
    rcases hy with ⟨i, -, rfl⟩ | ⟨i, -, rfl⟩ <;>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx <;> rcases hx with rfl | rfl
    · exact hne (by simp)
    · exact hne (by simp)
    · exact fun h => absurd (σ (Sum.inl 0)).2 (by simp only [a] at h; omega)
    · exact fun h => absurd (σ (Sum.inl 1)).2 (by simp only [b] at h; omega)
  rw [show interiorClusterOrder (n := n) (m := m) σ = [] ++ b :: a :: (X ++ R) by
      simp [interiorClusterOrder, a, b, X, R, List.append_assoc],
    sortingSign_swap_adjacent [] (X ++ R) (x := b) (y := a) (hne (by simp)),
    show ([] : List (ℤ × ℕ)) ++ a :: b :: (X ++ R) = [] ++ ([a, b] ++ (X ++ R)) from rfl,
    sortingSign_swap_blocks [] [a, b] X R hX,
    Int.negOnePow_even (degreeTotal [a, b] * degreeTotal X) (Even.mul_right
      ⟨(n : ℤ) + 1, by simp [degreeTotal, a, b]⟩ _), one_mul, Int.negOnePow_mul_self]
  refine congrArg (_ * ·) (congrArg sortingSign ?_)
  simp [keyed, X, R, a, b, pointDimension, pointKey, List.finRange_succ, Function.comp_def]

end Sign

variable {n : ℕ} {P : PolarisedManifold n} {q : ℕ} {lam : P.PairForm q} {ι : Type}
  {V : Interaction n P.M ι} {G : GaugeData n P.M P.N}

/-- The path that stays at the given gauge data. -/
private def constantPath (G : GaugeData n P.M P.N) : GaugeFormPath G where
  order := 1
  coeff := fun _ => 1
  eta := fun _ => G.eta
  chi := fun _ => G.chi
  chiDual := fun _ => G.chiDual

open GaugeFormPath in
/-- The integrand of a graph is absolutely integrable. -/
private theorem isConfigurationIntegrable_graph (hG : IsStokesGaugeData P G) {k : ℕ}
    {τ : Fin k → V.Monomial} {l : List (G.variables ι).Point}
    {Γ : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length} (hΓ : IsGraph V G τ l Γ) :
    IsConfigurationIntegrable P.orientation P.boundaryOrientation
      (graphIntegrand V G τ l Γ) := by
  have hD : (constantPath G).IsSmooth := by
    refine ⟨fun _ => hG.smooth_eta, fun _ => ?_, fun _ => ?_⟩
    · first
        | exact hG.smooth_chi
        | (cases hG; assumption)
    · first
        | exact hG.smooth_chiDual
        | (cases hG; assumption)
  have h := isConfigurationIntegrable_graphIntegrand hG.incl_eq hG.smooth_eta hD hΓ 0
  have key : ∀ E, E = G.eta → ∀ C, C = G.chi → ∀ C', C' = G.chiDual →
      IsConfigurationIntegrable P.orientation P.boundaryOrientation
        (graphIntegrand V ({ G with eta := E, chi := C, chiDual := C' } : GaugeData n P.M P.N)
          τ l Γ) →
      IsConfigurationIntegrable P.orientation P.boundaryOrientation
        (graphIntegrand V G τ l Γ) := by
    rintro _ rfl _ rfl _ rfl h
    exact h
  refine key ((constantPath G).at' 0).eta ?_ ((constantPath G).at' 0).chi ?_
    ((constantPath G).at' 0).chiDual ?_ h
  · first
      | (simp [GaugeFormPath.at', constantPath]; done)
      | (dsimp only [GaugeFormPath.at', constantPath]; simp; done)
      | (ext; simp [GaugeFormPath.at', constantPath])
  · first
      | (simp [GaugeFormPath.at', constantPath]; done)
      | (dsimp only [GaugeFormPath.at', constantPath]; simp; done)
      | (ext; simp [GaugeFormPath.at', constantPath])
  · first
      | (simp [GaugeFormPath.at', constantPath]; done)
      | (dsimp only [GaugeFormPath.at', constantPath]; simp; done)
      | (ext; simp [GaugeFormPath.at', constantPath])

/-- The signs of the orders of the two faces make that of ordering the vertices by parts. -/
theorem signValue_interiorClusterOrder_mul {j o K : ℕ} (e : Fin (j + 2) ⊕ Fin o ≃ Fin K)
    (σ₀ : Fin (j + 2) ⊕ Fin 0 ≃ Fin (j + 2)) (hσ₀ : ∀ i, σ₀ (Sum.inl i) = i)
    (l : List (G.variables ι).Point) :
    (((sortingSign (interiorClusterOrder (n := n) (m := boundaryCount G l) e) : ℤˣ) : ℤ) : ℝ) *
        (((sortingSign (interiorClusterOrder (n := n) (m := 0) σ₀) : ℤˣ) : ℤ) : ℝ) =
      signValue ((closedSplit l).unitsSign e) := by
  rw [show (((sortingSign (interiorClusterOrder (n := n) (m := boundaryCount G l) e) : ℤˣ) : ℤ) : ℝ) =
      signValue (sortingSign (interiorClusterOrder (n := n) (m := boundaryCount G l) e)) from rfl,
    show (((sortingSign (interiorClusterOrder (n := n) (m := 0) σ₀) : ℤˣ) : ℤ) : ℝ) =
      signValue (sortingSign (interiorClusterOrder (n := n) (m := 0) σ₀)) from rfl,
    ← signValue_mul, ← splitSign_eq_unitsSign, splitSign_eq_sortingSign,
    sortingSign_interiorClusterOrder, sortingSign_interiorClusterOrder]
  refine congrArg signValue ?_
  rw [sortingSign_eq_one (l := keyed (pointDimension n) pointKey
    ((((List.finRange 0).map fun i => Sum.inl (σ₀ (Sum.inr i))) ++
      (List.finRange 0).map Sum.inr ++
      (List.finRange (j + 2)).map fun i => Sum.inl (σ₀ (Sum.inl i))) :
        List (Fin (j + 2) ⊕ Fin 0))) (by
      simp only [keyed, List.finRange_zero, List.map_nil, List.nil_append, List.map_map, hσ₀]
      exact List.pairwise_map.2 ((List.pairwise_le_finRange _).imp fun h => h)), mul_one,
    mul_right_comm, Int.units_mul_self, one_mul]
  refine congrArg sortingSign (congrArg (keyed (pointDimension n) pointKey) ?_)
  have hv : ∀ b, (closedSplit l).vertexEquiv (Sum.inr b) = b := fun b =>
    congrFun (closedSplit_vertex l) b
  simp [hv, show boundaryCount G ([] : List (G.variables ι).Point) = 0 from rfl]

/-- Renumbering the places of a cluster does not change the integral of its face. -/
theorem configurationIntegral_interiorClusterFace_congr {j j' o o' k m : ℕ}
    (σ : Fin (j + 2) ⊕ Fin o ≃ Fin k) (σ' : Fin (j' + 2) ⊕ Fin o' ≃ Fin k) (hj : j = j')
    (ho : o = o') (hl : ∀ i, σ (Sum.inl i) = σ' (Sum.inl (Fin.cast (by rw [hj]) i)))
    (hr : ∀ i, σ (Sum.inr i) = σ' (Sum.inr (Fin.cast ho i)))
    (F : (Fin k → P.M) → (Fin m → P.N) → List (HomForm (ConfigurationVector n k m))) :
    configurationIntegral P.orientation P.boundaryOrientation (fun x y w =>
        ((1 : ℝ) : ℂ) * (interiorClusterFace σ P.orientation F x y w : ℂ)) =
      configurationIntegral P.orientation P.boundaryOrientation (fun x y w =>
        ((1 : ℝ) : ℂ) * (interiorClusterFace σ' P.orientation F x y w : ℂ)) := by
  subst hj
  subst ho
  obtain rfl : σ = σ' := Equiv.ext fun i => by
    rcases i with i | i
    · simpa using hl i
    · simpa using hr i
  rfl

variable {K : ℕ} {τ : Fin K → V.Monomial} {l : List (G.variables ι).Point}

section Face

variable {j o : ℕ} {e : Fin (j + 2) ⊕ Fin o ≃ Fin K}
  {Q₁ : (closedSplit l).OuterEdge e τ → (closedSplit l).OuterEdge e τ ⊕ Fin l.length}
  {Q₂ : (closedSplit l).InnerEdge e τ →
    (closedSplit l).InnerEdge e τ ⊕ Fin ([] : List (G.variables ι).Point).length}
  {g g' : (closedSplit l).InnerEdge e τ}
  {i₂ : Fin (graphSlots V G _ ([] : List (G.variables ι).Point) Q₂).length}
  {i : Fin (graphSlots V G τ l (splitGraph (closedSplit l) e Q₁ Q₂)).length}

/-- The product of a closed cluster with the mark inside and the others, on split vectors, with
all signs in front. -/
theorem exists_sign_markedFactors_split (hG : IsStokesGaugeData P G) (hq : q + 1 = n)
    (h₁ : IsGraph V G _ l Q₁) (h₂ : IsGraph V G _ ([] : List (G.variables ι).Point) Q₂)
    (hi₂ : (graphSlots V G _ [] Q₂).get i₂ = Sum.inr g) (hg : Q₂ g = Sum.inl g')
    (hi : (graphSlots V G τ l (splitGraph (closedSplit l) e Q₁ Q₂)).get i =
      Sum.inr ((closedSplit l).innerInsertion e g)) :
    ∃ s : ℝ, signValue (graphSign (splitGraph (closedSplit l) e Q₁ Q₂)) *
          (-1) ^ slotDegreeSum (splitGraph (closedSplit l) e Q₁ Q₂)
            ((graphSlots V G τ l (splitGraph (closedSplit l) e Q₁ Q₂)).take i) * s =
        signValue ((closedSplit l).unitsSign e) * (-1) ^ (o * (n + 1) + boundaryCount G l * n) *
          (signValue (graphSign Q₂) *
            (-1) ^ slotDegreeSum Q₂
              ((graphSlots V G _ ([] : List (G.variables ι).Point) Q₂).take i₂)) ∧
      ∀ (x : Fin K → P.M) (y : Fin (boundaryCount G l) → P.N) {L D : ℕ}
        (hD : L = o * (n + 1) + boundaryCount G l * n + D)
        (w : Fin L → ConfigurationVector n K (boundaryCount G l))
        (w₁ : Fin (o * (n + 1) + boundaryCount G l * n) →
          ConfigurationVector n o (boundaryCount G l))
        (w₂ : Fin D → ConfigurationVector n (j + 2) 0),
        (∀ r, ((fun v => (w r).1 (e (Sum.inr v)), (w r).2) :
            ConfigurationVector n o (boundaryCount G l)) =
          Fin.append w₁ (fun _ => 0) (Fin.cast hD r)) →
        (∀ r, ((fun v => (w r).1 (e (Sum.inl v)), 0) : ConfigurationVector n (j + 2) 0) =
          Fin.append (fun _ => 0) w₂ (Fin.cast hD r)) →
        wedgeValue (valueList G (markedFactors lam (splitGraph (closedSplit l) e Q₁ Q₂) i) x y) w =
          s * ((signValue (graphSign Q₁) * wedgeValue ((graphSlots V G _ l Q₁).map
              (slotHom Q₁ (fun v => x (e (Sum.inr v))) y)) w₁) *
            wedgeValue (valueList G (markedFactors lam Q₂ i₂) (fun v => x (e (Sum.inl v)))
              Fin.elim0) w₂) := by
  set c : ℝ := signValue (graphSign (splitGraph (closedSplit l) e Q₁ Q₂)) *
    (-1) ^ slotDegreeSum (splitGraph (closedSplit l) e Q₁ Q₂)
      ((graphSlots V G τ l (splitGraph (closedSplit l) e Q₁ Q₂)).take i)
  have hc : c * c = 1 := by
    simp only [c]
    rw [mul_mul_mul_comm, signValue_mul_self, one_mul, ← pow_add, Even.neg_one_pow ⟨_, rfl⟩]
  refine ⟨c * (signValue ((closedSplit l).unitsSign e) *
    (-1) ^ (o * (n + 1) + boundaryCount G l * n) * (signValue (graphSign Q₂) *
      (-1) ^ slotDegreeSum Q₂
        ((graphSlots V G _ ([] : List (G.variables ι).Point) Q₂).take i₂))),
    by rw [← mul_assoc, hc, one_mul], ?_⟩
  intro x y L D hD w w₁ w₂ hw₁ hw₂
  have h := wedgeValue_markedFactors_split (lam := lam) e hG.deg_le hq h₁ h₂ hi₂ hg hi x y
    (N := L) (D := D) hD (w := w) (w₁ := w₁) (w₂ := w₂)
    (fun r => by
      refine Eq.trans ?_ (hw₁ r)
      refine Prod.ext rfl (funext fun b => ?_)
      show (w r).2 ((closedSplit l).outer.vertex b) = _
      rw [closedSplit_vertex]
      rfl)
    (fun r => by
      refine Eq.trans ?_ (hw₂ r)
      exact Prod.ext rfl (funext fun b => Fin.elim0 b))
  rw [show (y ∘ (closedSplit l).inner.vertex) = Fin.elim0 from
    funext fun b => Fin.elim0 b, show x ∘ e ∘ Sum.inr = fun v => x (e (Sum.inr v)) from rfl,
    show x ∘ e ∘ Sum.inl = fun v => x (e (Sum.inl v)) from rfl] at h
  change c * _ = _ at h
  linear_combination (c * 1) * h -
    wedgeValue (valueList G (markedFactors lam (splitGraph (closedSplit l) e Q₁ Q₂) i) x y) w * hc

/-- **The face of a closed cluster with the mark inside**, in any numbering of its points. -/
theorem configurationIntegral_face_splitGraph (hG : IsStokesGaugeData P G)
    (hlam : IsSmoothOnTwoPoints P lam) (hq : q + 1 = n)
    (σ₀ : Fin (j + 2) ⊕ Fin 0 ≃ Fin (j + 2)) (hσ₀ : ∀ v, σ₀ (Sum.inl v) = v)
    (h₁ : IsGraph V G _ l Q₁) (h₂ : IsGraph V G _ ([] : List (G.variables ι).Point) Q₂)
    (hi₂ : (graphSlots V G _ [] Q₂).get i₂ = Sum.inr g) (hg : Q₂ g = Sum.inl g')
    (hi : (graphSlots V G τ l (splitGraph (closedSplit l) e Q₁ Q₂)).get i =
      Sum.inr ((closedSplit l).innerInsertion e g)) :
    (((graphSign (splitGraph (closedSplit l) e Q₁ Q₂) : ℤˣ) : ℤ) : ℂ) *
          (-1) ^ slotDegreeSum (splitGraph (closedSplit l) e Q₁ Q₂)
            ((graphSlots V G τ l (splitGraph (closedSplit l) e Q₁ Q₂)).take i) *
        configurationIntegral P.orientation P.boundaryOrientation (fun x y w =>
          ((1 : ℝ) : ℂ) * (interiorClusterFace e P.orientation
            (valueList G (markedFactors lam (splitGraph (closedSplit l) e Q₁ Q₂) i)) x y w : ℂ)) =
      ((((graphSign Q₂ : ℤˣ) : ℤ) : ℂ) *
            (-1) ^ slotDegreeSum Q₂
              ((graphSlots V G _ ([] : List (G.variables ι).Point) Q₂).take i₂) *
          configurationIntegral (m := 0) P.orientation P.boundaryOrientation (fun x y w =>
            ((1 : ℝ) : ℂ) * (interiorClusterFace σ₀ P.orientation
              (valueList G (markedFactors lam Q₂ i₂)) x y w : ℂ))) *
        configurationIntegral P.orientation P.boundaryOrientation
          (graphIntegrand V G _ l Q₁) := by
  classical
  obtain ⟨s, hs, hF⟩ := exists_sign_markedFactors_split (lam := lam) (i := i) hG hq h₁ h₂ hi₂ hg hi
  set m := boundaryCount G l
  set D := o * (n + 1) + m * n
  set U := signValue ((closedSplit l).unitsSign e) with hU
  have hreg : ∀ f ∈ markedFactors lam Q₂ i₂, f.IsRegular :=
    isRegular_markedFactors hG h₂ (Finset.mem_filter.2 ⟨Finset.mem_univ _, g, g', hi₂, hg⟩) hlam
  have hface : configurationIntegral P.orientation P.boundaryOrientation (fun x y w =>
        ((1 : ℝ) : ℂ) * (interiorClusterFace e P.orientation
          (valueList G (markedFactors lam (splitGraph (closedSplit l) e Q₁ Q₂) i)) x y w : ℂ)) =
      ((s * ((-1) ^ (n * m + (n + 1) * D) * U) : ℝ) : ℂ) *
        (configurationIntegral (m := 0) P.orientation P.boundaryOrientation (fun x y w =>
            ((1 : ℝ) : ℂ) * (interiorClusterFace σ₀ P.orientation
              (valueList G (markedFactors lam Q₂ i₂)) x y w : ℂ)) *
          configurationIntegral P.orientation P.boundaryOrientation
            (graphIntegrand V G _ l Q₁)) := by
    apply configurationIntegral_firstBulk P.orientation P.boundaryOrientation _ Fin.elim0 Fin.elim0
    pick_goal -1
    · intro c x e' y hinj _ hint
      rw [interiorClusterFace_split e σ₀ P.orientation _
        (fun x y w => signValue (graphSign Q₁) *
          wedgeValue ((graphSlots V G _ l Q₁).map (slotHom Q₁ x y)) w)
        (valueList G (markedFactors lam Q₂ i₂)) hσ₀
        Fin.elim0 Fin.elim0 s hF c x e' y fun ε hε u hu w =>
          exists_tendsto_interiorCluster σ₀ hG.incl_eq hG.smooth_eta hreg (fun _ => x 0) (hint 0) _
            hε hu w,
        signValue_interiorClusterOrder_mul e σ₀ hσ₀ l, ← hU,
        graphIntegrand_eq_graphSign Q₁ h₁]
      simp only [signValue, D, m]
      push_cast
      ac_rfl
    case hF₂ => exact isConfigurationIntegrable_graph hG h₁
    case hF₁ =>
      refine IsConfigurationIntegrable.mul_left _ ?_
      first
        | exact isConfigurationIntegrable_interiorClusterFace σ₀ hG.incl_eq hG.smooth_eta hreg
        | (apply isConfigurationIntegrable_interiorClusterFace <;>
            first | assumption | exact hG.incl_eq | exact hG.smooth_eta | exact hG.deg_le)
        | exact isConfigurationIntegrable_interiorClusterFace
    case hF =>
      have hQ : IsGraph V G τ l (splitGraph (closedSplit l) e Q₁ Q₂) :=
        (isGraph_splitGraph (closedSplit l) e Q₁ Q₂).2 ⟨h₁, h₂⟩
      have hgs : splitGraph (closedSplit l) e Q₁ Q₂ ((closedSplit l).innerInsertion e g) =
          Sum.inl ((closedSplit l).innerInsertion e g') := by
        first
          | simp [splitGraph, hg]
          | (rw [splitGraph_innerInsertion, hg]; rfl)
          | exact splitGraph_innerInsertion
      have hreg' : ∀ f ∈ markedFactors lam (splitGraph (closedSplit l) e Q₁ Q₂) i, f.IsRegular :=
        isRegular_markedFactors hG hQ
          (Finset.mem_filter.2 ⟨Finset.mem_univ _, _, _, hi, hgs⟩) hlam
      first
        | exact (isConfigurationIntegrable_interiorClusterFace e hG.incl_eq hG.smooth_eta
            hreg').mul_left _
        | (refine IsConfigurationIntegrable.mul_left _ ?_
           apply isConfigurationIntegrable_interiorClusterFace <;>
            first | assumption | exact hG.incl_eq | exact hG.smooth_eta | exact hG.deg_le)
        | exact isConfigurationIntegrable_stratumFace
  have hsign : signValue (graphSign (splitGraph (closedSplit l) e Q₁ Q₂)) *
        (-1) ^ slotDegreeSum (splitGraph (closedSplit l) e Q₁ Q₂)
          ((graphSlots V G τ l (splitGraph (closedSplit l) e Q₁ Q₂)).take i) *
        (s * ((-1) ^ (n * m + (n + 1) * D) * U)) =
      signValue (graphSign Q₂) * (-1) ^ slotDegreeSum Q₂
        ((graphSlots V G _ ([] : List (G.variables ι).Point) Q₂).take i₂) := by
    have heven : ((-1 : ℝ) ^ D) * (-1) ^ (n * m + (n + 1) * D) = 1 := by
      rw [← pow_add]
      refine Even.neg_one_pow ?_
      rw [show D + (n * m + (n + 1) * D) = 2 * D + (n * (n + 1)) * o + m * (n * (n + 1)) by
        simp only [D]; ring]
      exact ((even_two_mul D).add (n.even_mul_succ_self.mul_right o)).add
        (n.even_mul_succ_self.mul_left m)
    rw [← mul_assoc, hs, show U * (-1) ^ D * (signValue (graphSign Q₂) *
        (-1) ^ slotDegreeSum Q₂ ((graphSlots V G _ ([] : List (G.variables ι).Point) Q₂).take i₂)) *
        ((-1) ^ (n * m + (n + 1) * D) * U) = (U * U) * ((-1) ^ D * (-1) ^ (n * m + (n + 1) * D)) *
        (signValue (graphSign Q₂) *
          (-1) ^ slotDegreeSum Q₂
            ((graphSlots V G _ ([] : List (G.variables ι).Point) Q₂).take i₂)) by ring,
      heven, hU, signValue_mul_self, one_mul, one_mul]
  rw [hface, ← mul_assoc, ← mul_assoc]
  have hsignC := congrArg (fun r : ℝ => (r : ℂ)) hsign
  simp only [signValue] at hsignC
  push_cast at hsignC ⊢
  rw [hsignC]

end Face

variable {S : InteriorStratum K}
  {Q₁ : (closedSplit l).OuterEdge S.points τ →
    (closedSplit l).OuterEdge S.points τ ⊕ Fin l.length}
  {Q₂ : (closedSplit l).InnerEdge S.points τ →
    (closedSplit l).InnerEdge S.points τ ⊕ Fin ([] : List (G.variables ι).Point).length}

/-- **The face of a closed cluster with the mark inside** is that of the cluster alone times the
integral of the graph of the others. -/
theorem markedFaceValue_splitGraph (hG : IsStokesGaugeData P G)
    (hlam : IsSmoothOnTwoPoints P lam) (hq : q + 1 = n)
    (h₁ : IsGraph V G _ l Q₁) (h₂ : IsGraph V G _ ([] : List (G.variables ι).Point) Q₂)
    {g g' : (closedSplit l).InnerEdge S.points τ}
    {i₂ : Fin (graphSlots V G _ ([] : List (G.variables ι).Point) Q₂).length}
    (hi₂ : (graphSlots V G _ [] Q₂).get i₂ = Sum.inr g) (hg : Q₂ g = Sum.inl g')
    {i : Fin (graphSlots V G τ l (splitGraph (closedSplit l) S.points Q₁ Q₂)).length}
    (hi : (graphSlots V G τ l (splitGraph (closedSplit l) S.points Q₁ Q₂)).get i =
      Sum.inr ((closedSplit l).innerInsertion S.points g)) :
    markedFaceValue lam (splitGraph (closedSplit l) S.points Q₁ Q₂) i (Sum.inr S) =
      markedFaceValue lam Q₂ i₂ (Sum.inr (topStratum (S.1.card - 2))) *
        configurationIntegral P.orientation P.boundaryOrientation
          (graphIntegrand V G _ l Q₁) := by
  have h := configurationIntegral_face_splitGraph (lam := lam) hG hlam hq
    (Equiv.sumEmpty (Fin (S.1.card - 2 + 2)) (Fin 0)) (fun _ => rfl) h₁ h₂ hi₂ hg hi
  simp only [markedFaceValue, stratumFace]
  refine h.trans (congrArg₂ (· * ·) (congrArg₂ (· * ·) rfl ?_) rfl)
  exact (configurationIntegral_interiorClusterFace_congr (topStratum (S.1.card - 2)).points
    (Equiv.sumEmpty (Fin (S.1.card - 2 + 2)) (Fin 0)) (by simp [topStratum]) (by simp [topStratum])
    (fun i => topStratum_points _ i)
    (fun i => (Fin.cast (by simp [topStratum]) i : Fin 0).elim0)
    (valueList G (markedFactors lam Q₂ i₂))).symm

end QuantisationTheory.BVBFV
