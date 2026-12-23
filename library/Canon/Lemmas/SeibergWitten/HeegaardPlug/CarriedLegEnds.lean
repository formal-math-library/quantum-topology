/-
Ends of both copies of a Heegaard plug along two legs of a way.
-/
import Canon.Lemmas.MonopoleFloer.Lines.FrameChanges
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ArrivedEnds
import Canon.Lemmas.SeibergWitten.HeegaardPlug.CopiedEnds
import Canon.Lemmas.SeibergWitten.HeegaardPlug.CopyLegEnds
import Canon.Lemmas.SeibergWitten.HeegaardPlug.OppositeMonopole
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SwapMatrix
import Canon.Lemmas.SeibergWitten.HeegaardPlug.TurnDiscs
import Canon.Lemmas.SeibergWitten.VortexSurface.NearbyOver

/-!
# Ends of both copies along two legs

Two copies of a Heegaard plug have ways with two legs, one after the other. The ends of both copies
begin at the reference paths of static ends. Along the first leg they move with the limits. There
they arrive at fields which are near the fields of a plug, and from these the second leg carries
them to the last stop. There they represent static ends again. All this is known for one strength
`r` of the field. Here it is put together.

## Main result

* `SeibergWitten.HeegaardPlug.AlignedField.hasCopyLegEnds`: **both copies have ends along the two
  legs.**
-/

open ContinuousLinearMap Filter FloerAnalysis HeegaardFloer Manifold MeasureTheory MonopoleFloer Set
open FloerAnalysis.Orientation FurtherProofs.InstantonKnot FurtherProofs.MonopoleKnot
open Metric SeibergWitten.LargeField SeibergWitten.VortexSurface SymmetricProductSpace Topology
open UniformSpace
open scoped BoundedContinuousFunction ContDiff Manifold Matrix Quaternion

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten.HeegaardPlug

private theorem swapMatrix_mul_transpose {ι : Type*} [Fintype ι] [DecidableEq ι] (i h : ι) :
    swapMatrix i h * (swapMatrix i h).transpose = 1 := by
  obtain ⟨B, -, -, hB, h1⟩ := exists_continuous_swapMatrix i h
  exact hB ▸ (Matrix.mem_orthogonalGroup_iff _ _).1 (h1 1).1

private theorem isLeft_eq_of_swapMatrix_ne_zero {g : ℕ} {j h k l : Fin g ⊕ Fin g}
    (hj : j.isLeft = h.isLeft) (hkl : swapMatrix j h k l ≠ 0) : k.isLeft = l.isLeft := by
  obtain ⟨B, -, -, hB, h1⟩ := exists_continuous_swapMatrix j h
  obtain rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := (h1 1).2 k l (hB.symm ▸ hkl)
  exacts [rfl, hj, hj.symm]

private theorem arePartnerPaths_of_eq {H H' : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [NormedAddCommGroup H'] [InnerProductSpace ℝ H']
    {R S : PathOperator H} {R' S' : PathOperator H'}
    {J C : WithLp 2 (H × H') →L[ℝ] WithLp 2 (H × H')} {p q} (h : ArePartnerPaths R R' J C p q)
    (hS : S = R) (hS' : S' = R') : ArePartnerPaths S S' J C p q := by
  subst hS hS'
  exact h

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y]

/-- Ends at a point are ends at the same point with another name. -/
private theorem exists_ends_of_eq {H₁ : Type} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [CompleteSpace H₁] {Q Q' : DataPath Y ℂ} {w w' : closedBall (0 : ℂ) 1} (h : w = w')
    (x : (Q.datum w).Limit) (x' : (Q'.datum w).Limit)
    (a : MovedEnd H₁ (Completion (SmoothSection (Q.datum w).pairs)))
    (a' : MovedEnd H₁ (Completion (SmoothSection (Q'.datum w).pairs))) :
    ∃ (y : (Q.datum w').Limit) (y' : (Q'.datum w').Limit)
      (b : MovedEnd H₁ (Completion (SmoothSection (Q.datum w').pairs)))
      (b' : MovedEnd H₁ (Completion (SmoothSection (Q'.datum w').pairs))),
      ∀ Φ : ∀ z : closedBall (0 : ℂ) 1, (Q.datum z).Limit → (Q'.datum z).Limit →
        MovedEnd H₁ (Completion (SmoothSection (Q.datum z).pairs)) →
        MovedEnd H₁ (Completion (SmoothSection (Q'.datum z).pairs)) → Prop,
        Φ w x x' a a' → Φ w' y y' b b' := by
  subst h
  exact ⟨x, x', a, a', fun _ h => h⟩

variable {o : Manifold.Orientation (𝓡 3) Y} {E : AnalyticDiagram o} {or : E.Orientations}
  {c : OpenPartialHomeomorph E.Surface ℂ} {thin : Set (E.Surface × ℝ)} {T L w d : ℝ}
  {F : PlugField (-o) E.inclusion E.upper E.lower c thin T L} {A : Set Y} {H : Handle w d}
  {P : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ → E.Surface}
  {ν : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ × ℝ → ℂ} {ε δ δ₀ μ B : ℝ}
  {N : AlignedField F A H P ν ε δ μ B} {m : Y → Fin 3 → ℝ} {r : ℝ}
  {Z : StripSize (E.genus + 1 - 1)}

/-- A monopole of the datum is one of the field, in the opposite frame. -/
private theorem isStationary_datum_iff {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {X : DataPath Y V} {v : V} {G : ExactField (-o)} (hd : X.direction = m)
    (hf : X.frame v = fun k y => -G.frame k y) (hF : X.form v = r • G.field)
    {z : MonopoleFloer.Field Y} :
    IsStationary (X.isLocalFrameOn v) (X.datum v).field (X.datum v).perturbation z ↔
      IsStationary G.isFrame (fun y => G.vector (m y) y) (fun _ => (r • G.field, 0))
        (oppositeField z) := by
  subst hd
  have ho := ExactField.areOpposite_smul hf X.direction r
  have h2 : (X.datum v).perturbation = fun _ => (r • G.field, 0) := by
    rw [← hF]
    rfl
  rw [h2]
  refine ⟨fun h => ho.isStationary (X.isLocalFrameOn v) G.isFrame h, fun h => ?_⟩
  exact (congrArg (fun q => IsStationary (X.isLocalFrameOn v) (X.datum v).field
    (fun _ => (r • G.field, 0)) q) (oppositeField_oppositeField z)).mp
      (ho.symm.isStationary G.isFrame (X.isLocalFrameOn v) h)

/-- A path of monopoles goes through the gauge transforms of every other monopole with its label. -/
private theorem exists_gaugeField_eq_reverseField {V : Type} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {X : DataPath Y V} {τ : ℝ → V}
    {S : Set (MonopoleFloer.Field Y)} {z : ℝ → MonopoleFloer.Field Y} (h : X.IsMonopolePath τ S z)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {G : ExactField (-o)} (hd : X.direction = m)
    (hf : X.frame (τ t) = fun k y => -G.frame k y) (hF : X.form (τ t) = r • G.field)
    {x : MonopoleFloer.Field Y} (hx : IsStationary G.isFrame (fun y => G.vector (m y) y)
      (fun _ => (r • G.field, 0)) x) (hxS : oppositeField x ∈ S) :
    ∃ g ∈ gaugeGroup Y, gaugeField G.isFrame (fun y => G.vector (m y) y) g x =
      reverseField (fun _ => z t) 0 := by
  subst hd
  have ho := ExactField.areOpposite_smul hf X.direction r
  have h1 := ho.symm.isStationary G.isFrame (X.isLocalFrameOn (τ t)) hx
  have h2 : (X.datum (τ t)).perturbation = fun _ => (r • G.field, 0) := by
    rw [← hF]
    rfl
  obtain ⟨γ, hγ, h3⟩ := (h.1 t ht).2.2 _ hxS (by rw [h2]; exact h1)
  have h4 := ho.gaugeField (X.isLocalFrameOn (τ t)) G.isFrame γ (z t)
  have h5 : gaugeField (X.isLocalFrameOn (τ t)) (X.datum (τ t)).field γ (z t) = oppositeField x :=
    h3
  have h6 : gaugeField G.isFrame (fun y => G.vector (X.direction y) y) γ (oppositeField (z t)) =
      x :=
    h4.trans ((congrArg oppositeField h5).trans (oppositeField_oppositeField x))
  have hu0 (y : Y) : G.vector (X.direction y) y ≠ 0 :=
    (congrFun ho.field y).symm ▸ neg_ne_zero.2 ((X.datum (τ t)).field_ne_zero y)
  exact ⟨_, inv_mem_gaugeGroup hγ, h6 ▸ gaugeField_inv_gaugeField hu0 hγ _⟩

/-- Partner paths for the Green operators of the references are partner paths beside the strip. -/
private theorem arePartnerPaths_besideStrip {Q Q' : DataPath Y ℂ} {v : ℂ} {t : (Q.datum v).Limit}
    {t' : (Q'.datum v).Limit} (ht : t.term.toLinearMap.IsSymmetric)
    (ht' : t'.term.toLinearMap.IsSymmetric) {J C p p'}
    (h : ArePartnerPaths (greenSum Z.green (-(Q.datum v).green t.term))
      (greenSum Z.green (-(Q'.datum v).green t'.term)) J C p p') :
    ArePartnerPaths ((Q.datum v).besideStrip Z t.term) ((Q'.datum v).besideStrip Z t'.term) J C
      p p' :=
  arePartnerPaths_of_eq h
    (congrArg (greenSum Z.green)
      ((Q.datum v).adjoint_oppositeOperator_green ht t.isInvertible_line))
    (congrArg (greenSum Z.green)
      ((Q'.datum v).adjoint_oppositeOperator_green ht' t'.isInvertible_line))

/-- The limit of the monopole of an end. -/
private theorem AlignedField.IsOwnEnd.isLimitAt_form {G : ExactField (-o)} {Q : DataPath Y ℂ}
    {v : ℂ} {β : (Q.datum v).ZeroTerm} {z : MonopoleFloer.Field Y} {x : (Q.datum v).Limit}
    {H₁ : Type} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
    {a : MovedEnd H₁ (Completion (SmoothSection (Q.datum v).pairs))}
    (h : N.IsOwnEnd m r G β (oppositeField z) x a) {w : Y → Fin 3 → ℝ} (hw : w = r • G.field) :
    (Q.datum v).IsLimitAt w z x := by
  subst hw
  exact (congrArg (fun q => (Q.datum v).IsLimitAt (r • G.field) q x)
    (oppositeField_oppositeField z)).mp h.isLimitAt

variable [MeasurableSpace Y] [BorelSpace Y] {Ω : StripSigns E or P ν δ₀} {n₀ : ℕ}
  {s : FineScale w d}

/-- An end which is carried along a leg arrives at its last stop. -/
private theorem AlignedField.IsCarriedEnd.isArrivedEnd {R : FrameTurn Y} {K : ℝ → ExactField (-o)}
    {Q : DataPath Y ℂ} {γ : unitInterval → ℂ} {β : ∀ v, (Q.datum (γ v)).ZeroTerm}
    {z : ℝ → MonopoleFloer.Field Y} {x : ∀ v, (Q.datum (γ v)).Limit}
    {a₀ : MovedEnd (IntervalFunctions (E.genus + 1 - 1) Z.α Z.β)
      (Completion (SmoothSection (Q.datum (γ 0)).pairs))}
    {a₁ : MovedEnd (IntervalFunctions (E.genus + 1 - 1) Z.α Z.β)
      (Completion (SmoothSection (Q.datum (γ 1)).pairs))}
    (h : N.IsCarriedEnd m r R K β z x a₀ a₁) {G G' : ExactField (-o)} (hG : K 0 = G)
    (hG' : K 1 = G') (hQ : Q.direction = m)
    (hβ : ∀ v, ((Q.datum (γ v)).line (.const ℝ (β v))).IsInvertible)
    {C C' δ₁ : ℝ} {X₁ X₂ : WideCurve Y (E.genus + 1 - 1)}
    (h3 : ∀ (Q : DataPath Y ℂ) (v₀ v : ℂ) (β₀ : (Q.datum v₀).ZeroTerm)
      (β : (Q.datum v).ZeroTerm) (y y' : MonopoleFloer.Field Y) (x : (Q.datum v₀).Limit)
      (x' : (Q.datum v).Limit) (a a' : MovedEnd (IntervalFunctions (E.genus + 1 - 1) Z.α Z.β) _)
      (I : Completion (SmoothSection (Q.datum v₀).pairs) ≃ₗᵢ[ℝ]
        Completion (SmoothSection (Q.datum v).pairs)), Q.direction = m →
      ((Q.datum v₀).line (.const ℝ β₀)).IsInvertible →
      ((Q.datum v).line (.const ℝ β)).IsInvertible →
      N.IsArrivedEnd s m r C δ₁ G Z β₀ X₁ y x a →
      N.IsOwnEnd m r G' β y' x' a' → a'.β₁ = a.β₁ →
      (∀ q, imQ (y'.1 q) = R.form (fun _ q => imQ (y.1 q)) 0 q ∧
        y'.2 q = R.spinor (fun _ => y.2) 0 q) →
      (∀ V, IsTestField univ V → I.toContinuousLinearEquiv.toContinuousLinearMap.compLpL 2 volume
          ((Q.datum v₀).oppositePath 1 (turnBack (fun _ => N.exchangeUnit G.field)
            (N.exchangeUnit (N.inFrame G).field) 1 V)) =
        (Q.datum v).oppositePath 1 (turnBack (fun _ => N.exchangeUnit G'.field)
          (N.exchangeUnit (N.inFrame G').field) 1 (R.pair V))) →
      a'.n = I.toContinuousLinearEquiv.toContinuousLinearMap ∘L a.n →
      a'.n' = I.toContinuousLinearEquiv.toContinuousLinearMap ∘L a.n' →
      N.IsArrivedEnd s m r C' δ₁ G' Z β X₂ y' x' a')
    (h₀ : N.IsArrivedEnd s m r C δ₁ G Z (β 0) X₁ (reverseField (fun _ => z 0) 0) (x 0) a₀) :
    N.IsArrivedEnd s m r C' δ₁ G' Z (β 1) X₂ (reverseField (fun _ => z 1) 0) (x 1) a₁ := by
  subst hG hG'
  exact h.exists_coupling.elim fun I hI => h3 Q _ _ _ _ _ _ _ _ _ _ I hQ (hβ 0) (hβ 1) h₀
    h.isOwnEnd h.β₁_eq h.monopole_eq hI.1 hI.2.1 hI.2.2

/-- The ends which arrive at the last stop represent static ends. -/
private theorem AlignedField.representEnds_of_isCarriedEnd {N : AlignedField F A H P ν ε δ μ B}
    {Ω : StripSigns E or P ν δ₀} {n₀ : ℕ} {s : FineScale w d} {m : Y → Fin 3 → ℝ}
    {Z : StripSize (E.genus + 1 - 1)}
    {M : Matrix (Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1))
      (Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1)) ℝ}
    (hM : ∀ i j, M i j ≠ 0 → i.isLeft = j.isLeft) (hM1 : M * M.transpose = 1)
    {D : Fin 2 → ExactField (-o)} {l e : Fin 2 → N.StripLabel Ω s n₀ m} (hl : ∀ i, (l i).1.2 = 0)
    (he : ∀ i, (e i).1.2 = 0 ∧ (e i).1.1.2 = (l i).1.1.2 ∧ (l i).term Z = (e i).term Z ∧
      (e i).1.1.1.frame = (D i).frame ∧ (e i).1.1.1.field = (D i).field)
    {X₂ : Fin 2 → WideCurve Y (E.genus + 1 - 1)} {C' δ₁ r : ℝ}
    (hE : ∀ (Q Q' : DataPath Y ℂ) (v : ℂ), Q.direction = m → Q'.direction = m →
      ∀ (β : (Q.datum v).ZeroTerm) (β' : (Q'.datum v).ZeroTerm) (M J C₁)
        (G G' : ExactField (-o)), β.toLinearMap.IsSymmetric → β'.toLinearMap.IsSymmetric →
      ((Q.datum v).line (.const ℝ β)).IsInvertible →
      ((Q'.datum v).line (.const ℝ β')).IsInvertible → G.form = N.form → G'.form = N.form →
      (Q.frame v = fun k y => -G.frame k y) → (Q'.frame v = fun k y => -G'.frame k y) →
      M * M.transpose = 1 → (∀ i j, M i j ≠ 0 → i.isLeft = j.isLeft) →
      N.IsExchange s Z G G' M β β' J C₁ →
      ∀ D D' : ExactField (-o), D.frame = (e 0).1.1.1.frame → D.field = (e 0).1.1.1.field →
        D'.frame = (e 1).1.1.1.frame → D'.field = (e 1).1.1.1.field →
      ∀ k k' : N.StripLabel Ω s n₀ m, k.turns = (e 0).turns → k'.turns = (e 1).turns →
        k.term Z = (e 0).term Z → k'.term Z = (e 1).term Z →
      ∀ (y y' : MonopoleFloer.Field Y) (x x')
        (a a' : MovedEnd (IntervalFunctions (E.genus + 1 - 1) Z.α Z.β) _) (i : ℤ),
        N.IsArrivedEnd s m r C' δ₁ D Z β (X₂ 0) y x a → a.β₁ = k.term Z →
        N.IsArrivedEnd s m r C' δ₁ D' Z β' (X₂ 1) y' x' a' → a'.β₁ = k'.term Z →
        (∃ g ∈ gaugeGroup Y, gaugeField (e 0).1.1.1.isFrame (fun y => (e 0).1.1.1.vector (m y) y) g
          ((e 0).curve.monopole r) = y) →
        (∃ g ∈ gaugeGroup Y, gaugeField (e 1).1.1.1.isFrame (fun y => (e 1).1.1.1.vector (m y) y) g
          ((e 1).curve.monopole r) = y') →
        (Q'.datum v).HasDegree (reverseField (fun _ => y') 0) i →
        ArePartnerPaths ((Q.datum v).besideStrip Z β) ((Q'.datum v).besideStrip Z β') J C₁
          (a.path (Z.M / Z.r)) (a'.path (Z.M / Z.r)) →
        N.RepresentEnds Ω n₀ s m r Z β β' J C₁ (e 0).1.1 (e 1).1.1 i k k' x x' (a.path (Z.M / Z.r))
          (a'.path (Z.M / Z.r)))
    {Q : Fin 2 → DataPath Y ℂ} (hQ : ∀ i, (Q i).direction = m) {v : ℂ} {t : ((Q 0).datum v).Limit}
    {t' : ((Q 1).datum v).Limit} (ht : t.term.toLinearMap.IsSymmetric)
    (ht' : t'.term.toLinearMap.IsSymmetric) {J C₁ : DataPath.CopiesAt
      (IntervalFunctions (E.genus + 1 - 1) Z.α Z.β) (Q 0) (Q 1) v →L[ℝ]
        DataPath.CopiesAt (IntervalFunctions (E.genus + 1 - 1) Z.α Z.β) (Q 0) (Q 1) v}
    (hex : ∃ G G' : ExactField (-o), G.form = N.form ∧ G'.form = N.form ∧
      ((Q 0).frame v = fun k y => -G.frame k y) ∧ ((Q 1).frame v = fun k y => -G'.frame k y) ∧
        N.IsExchange s Z G G' M t.term t'.term J C₁)
    {y y' : MonopoleFloer.Field Y} {x : ((Q 0).datum v).Limit} {x' : ((Q 1).datum v).Limit}
    {a : MovedEnd (IntervalFunctions (E.genus + 1 - 1) Z.α Z.β)
      (Completion (SmoothSection ((Q 0).datum v).pairs))}
    {a' : MovedEnd (IntervalFunctions (E.genus + 1 - 1) Z.α Z.β)
      (Completion (SmoothSection ((Q 1).datum v).pairs))} {i : ℤ}
    (ha : N.IsArrivedEnd s m r C' δ₁ (D 0) Z t.term (X₂ 0) y x a) (hal : a.β₁ = (l 0).term Z)
    (ha' : N.IsArrivedEnd s m r C' δ₁ (D 1) Z t'.term (X₂ 1) y' x' a') (hal' : a'.β₁ = (l 1).term Z)
    (hy : ∃ g ∈ gaugeGroup Y, gaugeField (e 0).1.1.1.isFrame
      (fun y => (e 0).1.1.1.vector (m y) y) g ((e 0).curve.monopole r) = y)
    (hy' : ∃ g ∈ gaugeGroup Y, gaugeField (e 1).1.1.1.isFrame
      (fun y => (e 1).1.1.1.vector (m y) y) g ((e 1).curve.monopole r) = y')
    (hi : ((Q 1).datum v).HasDegree (reverseField (fun _ => y') 0) i)
    (hp : ArePartnerPaths (greenSum Z.green (-((Q 0).datum v).green t.term))
      (greenSum Z.green (-((Q 1).datum v).green t'.term)) J C₁ (a.path (Z.M / Z.r))
        (a'.path (Z.M / Z.r))) :
    N.RepresentEnds Ω n₀ s m r Z t.term t'.term J C₁ (e 0).1.1 (e 1).1.1 i (l 0) (l 1) x x'
      (a.path (Z.M / Z.r)) (a'.path (Z.M / Z.r)) := by
  obtain ⟨G, G', hG, hG', hf, hf', hex⟩ := hex
  have h1 (i) : (l i).turns = (e i).turns := by
    rw [AlignedField.StripLabel.turns, AlignedField.StripLabel.turns, hl i, (he i).1, (he i).2.1]
  refine hE (Q 0) (Q 1) v (hQ 0) (hQ 1) t.term t'.term M J C₁ G G' ht ht' t.isInvertible_line
    t'.isInvertible_line hG hG' hf hf' hM1 hM hex (D 0) (D 1) (he 0).2.2.2.1.symm
    (he 0).2.2.2.2.symm (he 1).2.2.2.1.symm (he 1).2.2.2.2.symm (l 0) (l 1) (h1 0) (h1 1)
    (he 0).2.2.1 (he 1).2.2.1 y y' x x' a a' i ha hal ha' hal' hy hy' hi ?_
  exact arePartnerPaths_of_eq hp
    (congrArg (greenSum Z.green)
      (((Q 0).datum v).adjoint_oppositeOperator_green ht t.isInvertible_line))
    (congrArg (greenSum Z.green)
      (((Q 1).datum v).adjoint_oppositeOperator_green ht' t'.isInvertible_line))

/-- Ends along the first leg, which go on along the second one, are ends of both copies. -/
private theorem AlignedField.hasCopyLegEnds_of_isCarriedEnd {V Λ : Type} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {act : Λ → ℝ} {lab : GradedLabel act → Set (MonopoleFloer.Field Y)}
    {g : Fin 2 → Λ} {X : Fin 2 → DataPath Y V} {τ τ' : ℝ → V} {Q Q' : DataPath Y ℂ}
    {ℓ ℓ' : unitInterval → closedBall (0 : ℂ) 1}
    {t : ∀ z : closedBall (0 : ℂ) 1, (Q.datum z).Limit}
    {t' : ∀ z : closedBall (0 : ℂ) 1, (Q'.datum z).Limit}
    {J C : ∀ z : closedBall (0 : ℂ) 1,
      DataPath.CopiesAt (IntervalFunctions (E.genus + 1 - 1) Z.α Z.β) Q Q' z →L[ℝ]
        DataPath.CopiesAt (IntervalFunctions (E.genus + 1 - 1) Z.α Z.β) Q Q' z}
    {f : ∀ z : closedBall (0 : ℂ) 1, (unitInterval →
      DataPath.CopiesAt (IntervalFunctions (E.genus + 1 - 1) Z.α Z.β) Q Q' z →L[ℝ]
        DataPath.CopiesAt (IntervalFunctions (E.genus + 1 - 1) Z.α Z.β) Q Q' z) → BorderFunction
        (SquarePaths (DataPath.CopiesAt (IntervalFunctions (E.genus + 1 - 1) Z.α Z.β) Q Q' z))
        (SquarePaths (DataPath.CopiesAt (IntervalFunctions (E.genus + 1 - 1) Z.α Z.β) Q Q' z))}
    {e₀ e₁ : Fin 2 → StopEnd E} {k k' : N.StripLabel Ω s n₀ m} {i : ℤ} {κ : ℝ}
    -- the first leg
    {z : Fin 2 → ℝ → MonopoleFloer.Field Y} {x : ∀ v, (Q.datum (ℓ v)).Limit}
    {x' : ∀ v, (Q'.datum (ℓ v)).Limit}
    {a : ∀ v, MovedEnd (IntervalFunctions (E.genus + 1 - 1) Z.α Z.β)
      (Completion (SmoothSection (Q.datum (ℓ v)).pairs))}
    {a' : ∀ v, MovedEnd (IntervalFunctions (E.genus + 1 - 1) Z.α Z.β)
      (Completion (SmoothSection (Q'.datum (ℓ v)).pairs))}
    (hz : ∀ n, (X n).IsMonopolePath τ (⋃ d, lab ⟨g n, d⟩) (z n))
    (hx : ∀ v : unitInterval, (Q.datum (ℓ v)).IsLimitAt ((X 0).form (τ v)) (z 0 v) (x v))
    (hx' : ∀ v : unitInterval, (Q'.datum (ℓ v)).IsLimitAt ((X 1).form (τ v)) (z 1 v) (x' v))
    (hc : DataPath.AreCarriedEnds Z.green t t' J C ℓ (k.term Z) (k'.term Z) x x'
      (fun v => (a v).path κ) fun v => (a' v).path κ)
    (h₀ : N.RepresentEnds Ω n₀ s m r Z (t (ℓ 0)).term (t' (ℓ 0)).term (J (ℓ 0)) (C (ℓ 0)) (e₀ 0)
      (e₀ 1) i k k' (x 0) (x' 0) ((a 0).path κ) ((a' 0).path κ))
    -- its ends go on
    {b : MovedEnd (IntervalFunctions (E.genus + 1 - 1) Z.α Z.β)
      (Completion (SmoothSection (Q.datum (ℓ' 0)).pairs))}
    {b' : MovedEnd (IntervalFunctions (E.genus + 1 - 1) Z.α Z.β)
      (Completion (SmoothSection (Q'.datum (ℓ' 0)).pairs))}
    {y : ∀ v, (Q.datum (ℓ' v)).Limit} {y' : ∀ v, (Q'.datum (ℓ' v)).Limit}
    (hΦ : ∀ Φ : ∀ z : closedBall (0 : ℂ) 1, (Q.datum z).Limit → (Q'.datum z).Limit →
      MovedEnd (IntervalFunctions (E.genus + 1 - 1) Z.α Z.β)
        (Completion (SmoothSection (Q.datum z).pairs)) →
      MovedEnd (IntervalFunctions (E.genus + 1 - 1) Z.α Z.β)
        (Completion (SmoothSection (Q'.datum z).pairs)) → Prop,
      Φ (ℓ 1) (x 1) (x' 1) (a 1) (a' 1) → Φ (ℓ' 0) (y 0) (y' 0) b b')
    -- the second leg
    {z' : Fin 2 → ℝ → MonopoleFloer.Field Y}
    {b₁ : MovedEnd (IntervalFunctions (E.genus + 1 - 1) Z.α Z.β)
      (Completion (SmoothSection (Q.datum (ℓ' 1)).pairs))}
    {b₁' : MovedEnd (IntervalFunctions (E.genus + 1 - 1) Z.α Z.β)
      (Completion (SmoothSection (Q'.datum (ℓ' 1)).pairs))}
    (hz' : ∀ n, (X n).IsMonopolePath τ' (⋃ d, lab ⟨g n, d⟩) (z' n))
    {R R' : FrameTurn Y} {G G' : ℝ → ExactField (-o)}
    (hG : ∀ v : unitInterval, (X 0).form (τ' v) = r • (G v).field)
    (hG' : ∀ v : unitInterval, (X 1).form (τ' v) = r • (G' v).field)
    (h₁ : N.IsCarriedEnd m r R G (Q := Q) (γ := fun v => ℓ' v) (fun v => (t (ℓ' v)).term) (z' 0) y b
      b₁)
    (h₁' : N.IsCarriedEnd m r R' G' (Q := Q') (γ := fun v => ℓ' v) (fun v => (t' (ℓ' v)).term)
      (z' 1) y' b' b₁')
    (hag : DataPath.AreAgreeingEnds Z.green t t' J C f ℓ' (k.term Z) (k'.term Z) y y' (b.path κ)
      (b'.path κ) (b₁.path κ) (b₁'.path κ))
    (h₂ : N.RepresentEnds Ω n₀ s m r Z (t (ℓ' 1)).term (t' (ℓ' 1)).term (J (ℓ' 1)) (C (ℓ' 1)) (e₁ 0)
      (e₁ 1) i k k' (y 1) (y' 1) (b₁.path κ) (b₁'.path κ)) :
    N.HasCopyLegEnds Ω n₀ s m r Z lab g X τ τ' Q Q' ℓ ℓ' t t' J C f e₀ e₁ := by
  refine ⟨z, z', x, x', fun v => (a v).path κ, fun v => (a' v).path κ, y, y', b.path κ, b'.path κ,
    b₁.path κ, b₁'.path κ, k, k', i, hz, hx, hx', hc, h₀, ?_, hz', ?_, ?_, h₁.isMovingLimit,
    h₁'.isMovingLimit, hag, h₂⟩
  · exact fun Φ hΦ₁ => hΦ (fun w x x' a a' => Φ w x x' (a.path κ) (a'.path κ)) hΦ₁
  · exact fun v => hG v ▸ h₁.isLimitAt v
  · exact fun v => hG' v ▸ h₁'.isLimitAt v

set_option maxHeartbeats 2000000 in -- the types of both copies are compared
/-- **Both copies have ends along the two legs**, for one strength `r` of the field. The ends begin
at the reference paths of the static ends `l` and arrive at those of `e`. The premises say what is
known for `r` along each leg and at each stop. -/
theorem AlignedField.hasCopyLegEnds {N : AlignedField F A H P ν ε δ μ B}
    {Ω : StripSigns E or P ν δ₀} {n₀ : ℕ} {s : FineScale w d} {m : Y → Fin 3 → ℝ}
    {Z : StripSize (E.genus + 1 - 1)}
    {j : Fin 2 → Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1)} (hj : (j 0).isLeft = (j 1).isLeft)
    {K : Fin 2 → ℝ × ℝ → ExactField (-o)}
    -- the labels at the beginning and at the end
    {l e : Fin 2 → N.StripLabel Ω s n₀ m} (hl : ∀ i, (l i).1.2 = 0)
    (he : ∀ i, (e i).1.2 = 0 ∧ (e i).1.1.2 = (l i).1.1.2 ∧ (l i).term Z = (e i).term Z ∧
      (e i).1.1.1.frame = (K i (4, 0)).frame ∧ (e i).1.1.1.field = (K i (4, 0)).field)
    {Λ : ∀ i, N.PlugLine s Z vortexProfile (l i).1.1.1.isFrame fun y => (l i).1.1.1.vector (m y) y}
    {R : Fin 2 → FrameTurn Y} {X₁ X₂ : Fin 2 → WideCurve Y (E.genus + 1 - 1)} {B' : Fin 2 → Set Y}
    {w₁ n₁ : Fin 2 → Y → Fin 3 → ℝ} {ε₁ C₀ C C' δ₁ r : ℝ}
    -- the first leg
    (hT : ∀ {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] (X : Fin 2 → DataPath Y W)
      (τ : ℝ → W), (∀ i, (X i).direction = m) → ContDiff ℝ ∞ τ →
      (∀ i t, (X i).frame (τ t) = fun k y => -(K i (2 + t, 0)).frame k y) →
      (∀ i, ∀ t ∈ Icc (0 : ℝ) 1, (X i).form (τ t) = r • (K i (2 + t, 0)).field) →
      ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (Q : Fin 2 → DataPath Y V) {S : Set V}
        (γ : ℝ → S) (ψ : ℝ → ℝ) (v₀ : unitInterval), (∀ i, (Q i).direction = m) →
      (∀ i z, (Q i).form z = 0) → ContDiff ℝ ∞ (fun v => (γ v : V)) → ContDiff ℝ ∞ ψ →
      (∀ v, ψ v ∈ Icc 0 1) → ψ v₀ = 0 →
      (∀ i v, (Q i).frame (γ v) = fun k y => -(K i (2 + ψ v, 0)).frame k y) →
      ∀ {t t' u u' J C₁ f}, (Q 0).AreSignsOver (Q 1) S Z.green t t' u u' J C₁ f →
      (∀ z : S, ∃ G G' : ExactField (-o), G.form = N.form ∧ G'.form = N.form ∧
        ((Q 0).frame z = fun k y => -G.frame k y) ∧ ((Q 1).frame z = fun k y => -G'.frame k y) ∧
        N.IsExchange s Z G G' (swapMatrix (j 0) (j 1)) (t z).term (t' z).term (J z) (C₁ z)) →
      ∃ (z : Fin 2 → ℝ → MonopoleFloer.Field Y)
        (x : ∀ v : unitInterval, ((Q 0).datum (γ v)).Limit)
        (x' : ∀ v : unitInterval, ((Q 1).datum (γ v)).Limit)
        (a : ∀ v : unitInterval, MovedEnd (IntervalFunctions (E.genus + 1 - 1) Z.α Z.β)
          (Completion (SmoothSection ((Q 0).datum (γ v)).pairs)))
        (a' : ∀ v : unitInterval, MovedEnd (IntervalFunctions (E.genus + 1 - 1) Z.α Z.β)
          (Completion (SmoothSection ((Q 1).datum (γ v)).pairs))),
        (∀ i, (X i).IsMonopolePath (fun v => τ (ψ v))
          (F.labelSet m ε₁ r (l i).1.1.2.1.1 (l i).1.1.2.2) (z i)) ∧
        (∀ i, z i v₀ = reverseField (fun _ => (l i).curve.monopole r) 0) ∧
        (∀ i, ∀ v ∈ Icc (0 : ℝ) 1, ∃ U, IsNearbyOver (l i).1.1.1.isFrame
          (fun y => (l i).1.1.1.vector (m y) y) (w₁ i) (n₁ i) (1 / 128) √r ((Λ i).start.A √r 0)
            ((Λ i).start.φ √r 0) (B' i) U (oppositeField (z i v))) ∧
        (∀ v : unitInterval,
          N.IsOwnEnd m r (K 0 (2 + ψ v, 0)) (t (γ v)).term (oppositeField (z 0 v)) (x v) (a v)) ∧
        (∀ v : unitInterval,
          N.IsOwnEnd m r (K 1 (2 + ψ v, 0)) (t' (γ v)).term (oppositeField (z 1 v)) (x' v) (a' v)) ∧
        (∀ v : unitInterval, (a v).β₁ = (l 0).term Z ∧
          (a v).n = ((Q 0).sliceChange (γ v₀) (γ v)).toContinuousLinearMap ∘L (a v₀).n ∧
          (a v).n' = ((Q 0).sliceChange (γ v₀) (γ v)).toContinuousLinearMap ∘L (a v₀).n') ∧
        (∀ v : unitInterval, (a' v).β₁ = (l 1).term Z ∧
          (a' v).n = ((Q 1).sliceChange (γ v₀) (γ v)).toContinuousLinearMap ∘L (a' v₀).n ∧
          (a' v).n' = ((Q 1).sliceChange (γ v₀) (γ v)).toContinuousLinearMap ∘L (a' v₀).n') ∧
        (l 0).IsPath (Q 0) (γ v₀) Z r (t (γ v₀)).term (x v₀) (a v₀) ∧
        (l 1).IsPath (Q 1) (γ v₀) Z r (t' (γ v₀)).term (x' v₀) (a' v₀) ∧
        DataPath.AreCarriedEnds Z.green t t' J C₁ (fun v => γ v) ((l 0).term Z) ((l 1).term Z) x x'
          (fun v => (a v).path (Z.M / Z.r)) fun v => (a' v).path (Z.M / Z.r))
    -- its ends arrive at the stop between the legs
    (hC₀ : ∀ i (Q : DataPath Y ℂ) {γ : ℝ → ℂ} {ψ : ℝ → ℝ}, ContDiff ℝ ∞ γ → ContDiff ℝ ∞ ψ →
      (∀ v, Q.frame (γ v) = fun k y => -(K i (2 + ψ v, 0)).frame k y) → Q.direction = m →
      (∀ z, Q.form z = 0) → ∀ {v v' : ℝ}, (ψ v = 0 ∨ ψ v = 1) → (ψ v' = 0 ∨ ψ v' = 1) →
        ‖(Q.sliceChange (γ v) (γ v')).toContinuousLinearMap‖ ≤ C₀)
    (h0 : ∀ i (Q : DataPath Y ℂ) (v₀ v : ℂ) (β₀ : (Q.datum v₀).ZeroTerm)
      (β : (Q.datum v).ZeroTerm) (y : MonopoleFloer.Field Y) (x₀ : (Q.datum v₀).Limit)
      (x : (Q.datum v).Limit)
      (a₀ : MovedEnd (IntervalFunctions (E.genus + 1 - 1) Z.α Z.β)
        (Completion (SmoothSection (Q.datum v₀).pairs)))
      (a : MovedEnd (IntervalFunctions (E.genus + 1 - 1) Z.α Z.β)
        (Completion (SmoothSection (Q.datum v).pairs)))
      (U : Y → SpinorPair), Q.direction = m → ((Q.datum v₀).line (.const ℝ β₀)).IsInvertible →
      ((Q.datum v).line (.const ℝ β)).IsInvertible →
      ‖(Q.sliceChange v₀ v).toContinuousLinearMap‖ ≤ C₀ → (l i).IsPath Q v₀ Z r β₀ x₀ a₀ →
      N.IsOwnEnd m r (K i (3, 0)) β y x a → a.β₁ = a₀.β₁ →
      a.n = (Q.sliceChange v₀ v).toContinuousLinearMap ∘L a₀.n →
      a.n' = (Q.sliceChange v₀ v).toContinuousLinearMap ∘L a₀.n' →
      IsStationary (K i (3, 0)).isFrame (fun y => (K i (3, 0)).vector (m y) y)
        (fun _ => (r • (K i (3, 0)).field, 0)) y →
      IsNearbyOver (l i).1.1.1.isFrame (fun y => (l i).1.1.1.vector (m y) y) (w₁ i) (n₁ i) (1 / 128)
        √r ((Λ i).start.A √r 0) ((Λ i).start.φ √r 0) (B' i) U y →
      N.IsArrivedEnd s m r C δ₁ (K i (3, 0)) Z β (X₁ i) y x a)
    -- the second leg
    (hR : ∀ {Q : Fin 2 → DataPath Y ℂ} {p : Fin 3 → closedBall (0 : ℂ) 1}, N.IsLegDisc m j K Q p →
      ∀ {t : ∀ z : closedBall (0 : ℂ) 1, ((Q 0).datum z).Limit}
        {t' : ∀ z : closedBall (0 : ℂ) 1, ((Q 1).datum z).Limit} {u u'}
        {J C₁ : ∀ z : closedBall (0 : ℂ) 1, DataPath.CopiesAt
          (IntervalFunctions (E.genus + 1 - 1) Z.α Z.β) (Q 0) (Q 1) z →L[ℝ]
            DataPath.CopiesAt (IntervalFunctions (E.genus + 1 - 1) Z.α Z.β) (Q 0) (Q 1) z} {f},
      DataPath.AreSignsOver (Q 0) (Q 1) (closedBall 0 1) Z.green t t' u u' J C₁ f →
      (∀ z : closedBall (0 : ℂ) 1, ∃ G G' : ExactField (-o), G.form = N.form ∧ G'.form = N.form ∧
        ((Q 0).frame z = fun k y => -G.frame k y) ∧ ((Q 1).frame z = fun k y => -G'.frame k y) ∧
          N.IsExchange s Z G G' (swapMatrix (j 0) (j 1)) (t z).term (t' z).term (J z) (C₁ z)) →
      ∀ {γ : ℝ → closedBall (0 : ℂ) 1}, ContDiff ℝ ∞ (fun v => (γ v : ℂ)) → ∀ {ψ : ℝ → ℝ},
      ContDiff ℝ ∞ ψ → (∀ v, ψ v ∈ Icc (0 : ℝ) 1) → ψ 0 = 0 → ψ 1 = 1 →
      (∀ v i, (Q i).frame (γ v) = fun l x => -(K i (3 + ψ v, 0)).frame l x) →
      ∀ {ℓ : unitInterval → closedBall (0 : ℂ) 1}, (∀ v, ℓ v = γ v) →
      ∀ {z₀ z₀' : MonopoleFloer.Field Y} {x₀ : ((Q 0).datum (ℓ 0)).Limit}
        {x₀' : ((Q 1).datum (ℓ 0)).Limit}
        {a₀ : MovedEnd (IntervalFunctions (E.genus + 1 - 1) Z.α Z.β)
          (Completion (SmoothSection ((Q 0).datum (ℓ 0)).pairs))}
        {a₀' : MovedEnd (IntervalFunctions (E.genus + 1 - 1) Z.α Z.β)
          (Completion (SmoothSection ((Q 1).datum (ℓ 0)).pairs))} {κ : ℝ},
      N.IsOwnEnd m r (K 0 (3, 0)) (t (ℓ 0)).term z₀ x₀ a₀ →
      N.IsOwnEnd m r (K 1 (3, 0)) (t' (ℓ 0)).term z₀' x₀' a₀' →
      ArePartnerPaths (greenSum Z.green (-((Q 0).datum (ℓ 0)).green (t (ℓ 0)).term))
        (greenSum Z.green (-((Q 1).datum (ℓ 0)).green (t' (ℓ 0)).term)) (J (ℓ 0)) (C₁ (ℓ 0))
          (a₀.path κ) (a₀'.path κ) →
      ∃ (z z' : ℝ → MonopoleFloer.Field Y) (x : ∀ v, ((Q 0).datum (ℓ v)).Limit)
        (x' : ∀ v, ((Q 1).datum (ℓ v)).Limit)
        (a₁ : MovedEnd (IntervalFunctions (E.genus + 1 - 1) Z.α Z.β)
          (Completion (SmoothSection ((Q 0).datum (ℓ 1)).pairs)))
        (a₁' : MovedEnd (IntervalFunctions (E.genus + 1 - 1) Z.α Z.β)
          (Completion (SmoothSection ((Q 1).datum (ℓ 1)).pairs))),
        z 0 = reverseField (fun _ => z₀) 0 ∧ z' 0 = reverseField (fun _ => z₀') 0 ∧ x 0 = x₀ ∧
        x' 0 = x₀' ∧
        N.IsCarriedEnd m r (R 0) (fun v => K 0 (3 + ψ v, 0)) (Q := Q 0) (γ := fun v => ℓ v)
          (fun v => (t (ℓ v)).term) z x a₀ a₁ ∧
        N.IsCarriedEnd m r (R 1) (fun v => K 1 (3 + ψ v, 0)) (Q := Q 1) (γ := fun v => ℓ v)
          (fun v => (t' (ℓ v)).term) z' x' a₀' a₁' ∧
        DataPath.AreAgreeingEnds Z.green t t' J C₁ f ℓ a₀.β₁ a₀'.β₁ x x' (a₀.path κ) (a₀'.path κ)
          (a₁.path κ) (a₁'.path κ))
    -- its monopoles
    (hM : ∀ i {ψ : ℝ → ℝ}, ContDiff ℝ ∞ ψ → (∀ v, ψ v ∈ Icc (0 : ℝ) 1) → ψ 0 = 0 →
      ∀ {Q : DataPath Y ℂ} {γ : unitInterval → ℂ} {β : ∀ v, (Q.datum (γ v)).ZeroTerm}
        {z : ℝ → MonopoleFloer.Field Y} {x : ∀ v, (Q.datum (γ v)).Limit}
        {a₀ : MovedEnd (IntervalFunctions (E.genus + 1 - 1) Z.α Z.β)
          (Completion (SmoothSection (Q.datum (γ 0)).pairs))}
        {a₁ : MovedEnd (IntervalFunctions (E.genus + 1 - 1) Z.α Z.β)
          (Completion (SmoothSection (Q.datum (γ 1)).pairs))},
      N.IsCarriedEnd m r (R i) (fun v => K i (3 + ψ v, 0)) β z x a₀ a₁ →
      z 0 ∈ F.labelSet m ε₁ r (l i).1.1.2.1.1 (l i).1.1.2.2 →
      ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (X : DataPath Y V) (τ : ℝ → V),
        X.direction = m → ContDiff ℝ ∞ τ →
        (∀ t, X.frame (τ t) = fun k y => -(K i (3 + t, 0)).frame k y) →
        (∀ t ∈ Icc (0 : ℝ) 1, X.form (τ t) = r • (K i (3 + t, 0)).field) →
        IsStationary (X.isLocalFrameOn (τ 0)) (X.datum (τ 0)).field (X.datum (τ 0)).perturbation
          (z 0) →
        X.IsMonopolePath (fun v => τ (ψ v)) (F.labelSet m ε₁ r (l i).1.1.2.1.1 (l i).1.1.2.2) z)
    -- its ends arrive at the last stop
    (h3 : ∀ i (Q : DataPath Y ℂ) (v₀ v : ℂ) (β₀ : (Q.datum v₀).ZeroTerm)
      (β : (Q.datum v).ZeroTerm) (y y' : MonopoleFloer.Field Y) (x : (Q.datum v₀).Limit)
      (x' : (Q.datum v).Limit)
      (a : MovedEnd (IntervalFunctions (E.genus + 1 - 1) Z.α Z.β)
        (Completion (SmoothSection (Q.datum v₀).pairs)))
      (a' : MovedEnd (IntervalFunctions (E.genus + 1 - 1) Z.α Z.β)
        (Completion (SmoothSection (Q.datum v).pairs)))
      (I : Completion (SmoothSection (Q.datum v₀).pairs) ≃ₗᵢ[ℝ]
        Completion (SmoothSection (Q.datum v).pairs)), Q.direction = m →
      ((Q.datum v₀).line (.const ℝ β₀)).IsInvertible →
      ((Q.datum v).line (.const ℝ β)).IsInvertible →
      N.IsArrivedEnd s m r C δ₁ (K i (3, 0)) Z β₀ (X₁ i) y x a →
      N.IsOwnEnd m r (K i (4, 0)) β y' x' a' → a'.β₁ = a.β₁ →
      (∀ q, imQ (y'.1 q) = (R i).form (fun _ q => imQ (y.1 q)) 0 q ∧
        y'.2 q = (R i).spinor (fun _ => y.2) 0 q) →
      (∀ V, IsTestField univ V → I.toContinuousLinearEquiv.toContinuousLinearMap.compLpL 2 volume
          ((Q.datum v₀).oppositePath 1 (turnBack (fun _ => N.exchangeUnit (K i (3, 0)).field)
            (N.exchangeUnit (N.inFrame (K i (3, 0))).field) 1 V)) =
        (Q.datum v).oppositePath 1 (turnBack (fun _ => N.exchangeUnit (K i (4, 0)).field)
          (N.exchangeUnit (N.inFrame (K i (4, 0))).field) 1 ((R i).pair V))) →
      a'.n = I.toContinuousLinearEquiv.toContinuousLinearMap ∘L a.n →
      a'.n' = I.toContinuousLinearEquiv.toContinuousLinearMap ∘L a.n' →
      N.IsArrivedEnd s m r C' δ₁ (K i (4, 0)) Z β (X₂ i) y' x' a')
    -- the monopoles of the static ends of the last stop
    (hst : ∀ i, IsStationary (e i).1.1.1.isFrame (fun y => (e i).1.1.1.vector (m y) y)
        (fun _ => (r • (e i).1.1.1.field, 0)) ((e i).curve.monopole r) ∧
      oppositeField ((e i).curve.monopole r) ∈
        F.labelSet m ε₁ r (l i).1.1.2.1.1 (l i).1.1.2.2)
    -- ends which arrive at the last stop represent its static ends
    (hE : ∀ (Q Q' : DataPath Y ℂ) (v : ℂ), Q.direction = m → Q'.direction = m →
      ∀ (β : (Q.datum v).ZeroTerm) (β' : (Q'.datum v).ZeroTerm)
        (M : Matrix (Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1))
          (Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1)) ℝ)
        (J C₁ : DataPath.CopiesAt (IntervalFunctions (E.genus + 1 - 1) Z.α Z.β) Q Q' v →L[ℝ]
          DataPath.CopiesAt (IntervalFunctions (E.genus + 1 - 1) Z.α Z.β) Q Q' v)
        (G G' : ExactField (-o)), β.toLinearMap.IsSymmetric → β'.toLinearMap.IsSymmetric →
      ((Q.datum v).line (.const ℝ β)).IsInvertible →
      ((Q'.datum v).line (.const ℝ β')).IsInvertible → G.form = N.form → G'.form = N.form →
      (Q.frame v = fun k y => -G.frame k y) → (Q'.frame v = fun k y => -G'.frame k y) →
      M * M.transpose = 1 → (∀ i j, M i j ≠ 0 → i.isLeft = j.isLeft) →
      N.IsExchange s Z G G' M β β' J C₁ →
      ∀ D D' : ExactField (-o), D.frame = (e 0).1.1.1.frame → D.field = (e 0).1.1.1.field →
        D'.frame = (e 1).1.1.1.frame → D'.field = (e 1).1.1.1.field →
      ∀ k k' : N.StripLabel Ω s n₀ m, k.turns = (e 0).turns → k'.turns = (e 1).turns →
        k.term Z = (e 0).term Z → k'.term Z = (e 1).term Z →
      ∀ (y y' : MonopoleFloer.Field Y) (x : (Q.datum v).Limit) (x' : (Q'.datum v).Limit)
        (a : MovedEnd (IntervalFunctions (E.genus + 1 - 1) Z.α Z.β)
          (Completion (SmoothSection (Q.datum v).pairs)))
        (a' : MovedEnd (IntervalFunctions (E.genus + 1 - 1) Z.α Z.β)
          (Completion (SmoothSection (Q'.datum v).pairs))) (i : ℤ),
        N.IsArrivedEnd s m r C' δ₁ D Z β (X₂ 0) y x a → a.β₁ = k.term Z →
        N.IsArrivedEnd s m r C' δ₁ D' Z β' (X₂ 1) y' x' a' → a'.β₁ = k'.term Z →
        (∃ g ∈ gaugeGroup Y, gaugeField (e 0).1.1.1.isFrame (fun y => (e 0).1.1.1.vector (m y) y) g
          ((e 0).curve.monopole r) = y) →
        (∃ g ∈ gaugeGroup Y, gaugeField (e 1).1.1.1.isFrame (fun y => (e 1).1.1.1.vector (m y) y) g
          ((e 1).curve.monopole r) = y') →
        (Q'.datum v).HasDegree (reverseField (fun _ => y') 0) i →
        ArePartnerPaths ((Q.datum v).besideStrip Z β) ((Q'.datum v).besideStrip Z β') J C₁
          (a.path (Z.M / Z.r)) (a'.path (Z.M / Z.r)) →
        N.RepresentEnds Ω n₀ s m r Z β β' J C₁ (e 0).1.1 (e 1).1.1 i k k' x x' (a.path (Z.M / Z.r))
          (a'.path (Z.M / Z.r)))
    -- the data with the one-forms
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {X : Fin 2 → DataPath Y V} {τ τ' : ℝ → V}
    {Λ' : Type} {act : Λ' → ℝ} {lab : GradedLabel act → Set (MonopoleFloer.Field Y)}
    {g : Fin 2 → Λ'}
    (hlab : ∀ i, F.labelSet m ε₁ r (l i).1.1.2.1.1 (l i).1.1.2.2 = ⋃ d, lab ⟨g i, d⟩)
    (hX : ∀ i, (X i).direction = m) (hτ : ContDiff ℝ ∞ τ) (hτ' : ContDiff ℝ ∞ τ')
    (hXf : ∀ i t, ((X i).frame (τ t) = fun k y => -(K i (2 + t, 0)).frame k y) ∧
      (X i).frame (τ' t) = fun k y => -(K i (3 + t, 0)).frame k y)
    (hXr : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, (X i).form (τ t) = r • (K i (2 + t, 0)).field ∧
      (X i).form (τ' t) = r • (K i (3 + t, 0)).field)
    -- the disc with the references, and the ways of both legs in it
    {Q : Fin 2 → DataPath Y ℂ} {p : Fin 3 → closedBall (0 : ℂ) 1} (hQ : N.IsLegDisc m j K Q p)
    {ψ : Fin 2 → ℝ → ℝ} {γ : Fin 2 → ℝ → closedBall (0 : ℂ) 1}
    (hψ : ∀ k, ContDiff ℝ ∞ (ψ k) ∧ (∀ t, ψ k t ∈ Icc 0 1) ∧ ψ k 0 = 0 ∧ ψ k 1 = 1 ∧
      ContDiff ℝ ∞ (fun t => (γ k t : ℂ)) ∧ ∀ i t, (Q i).frame (γ k t) = fun l x =>
        -(K i ((![2, 3] k : ℝ) + ψ k t, 0)).frame l x) (hγ1 : γ 0 1 = γ 1 0)
    {t t' u u' J C₁ f} (hf : (Q 0).AreSignsOver (Q 1) (closedBall 0 1) Z.green t t' u u' J C₁ f)
    (hex : ∀ z : closedBall (0 : ℂ) 1, ∃ G G' : ExactField (-o), G.form = N.form ∧
      G'.form = N.form ∧ ((Q 0).frame z = fun k y => -G.frame k y) ∧
        ((Q 1).frame z = fun k y => -G'.frame k y) ∧ N.IsExchange s Z G G' (swapMatrix (j 0) (j 1))
          (t z).term (t' z).term (J z) (C₁ z)) :
    N.HasCopyLegEnds Ω n₀ s m r Z lab g X (fun v => τ (ψ 0 v)) (fun v => τ' (ψ 1 v)) (Q 0) (Q 1)
      (fun v => γ 0 v) (fun v => γ 1 v) t t' J C₁ f (fun i => (l i).1.1)
        fun i => (e i).1.1 := by
  have hQ2 (i : Fin 2) (v : ℝ) : (Q i).frame (γ 0 v) = fun k y => -(K i (2 + ψ 0 v, 0)).frame k y :=
    (hψ 0).2.2.2.2.2 i v
  have hQ3 (v : ℝ) (i : Fin 2) : (Q i).frame (γ 1 v) = fun k y => -(K i (3 + ψ 1 v, 0)).frame k y :=
    (hψ 1).2.2.2.2.2 i v
  have e23 : 2 + ψ 0 (1 : unitInterval) = 3 := by
    rw [Icc.coe_one, (hψ 0).2.2.2.1]
    norm_num
  have e34 : 3 + ψ 1 (1 : unitInterval) = 4 := by
    rw [Icc.coe_one, (hψ 1).2.2.2.1]
    norm_num
  have e33 : 3 + ψ 1 (0 : unitInterval) = 3 := by
    rw [Icc.coe_zero, (hψ 1).2.2.1]
    norm_num
  have hγ2 : γ 0 (1 : unitInterval) = γ 1 (0 : unitInterval) := hγ1
  -- the first leg
  refine (hT X τ hX hτ (fun i t => (hXf i t).1) (fun i t ht => (hXr i t ht).1) Q (γ 0) (ψ 0) 0
    hQ.direction_eq hQ.form_eq (hψ 0).2.2.2.2.1 (hψ 0).1 (hψ 0).2.1 (hψ 0).2.2.1 hQ2 hf hex).elim
    fun z h => h.elim fun x h => h.elim fun x' h => h.elim fun a h => h.elim fun a' h => ?_
  have hz := h.1
  have hz0 := h.2.1
  have hU := h.2.2.1
  have ho := h.2.2.2.1
  have ho' := h.2.2.2.2.1
  have hβ := h.2.2.2.2.2.1
  have hβ' := h.2.2.2.2.2.2.1
  have hp := h.2.2.2.2.2.2.2.1
  have hp' := h.2.2.2.2.2.2.2.2.1
  have hc := h.2.2.2.2.2.2.2.2.2
  clear h
  -- its last stop
  have e23' : 2 + ψ 0 1 = 3 := e23
  have e34' : 3 + ψ 1 1 = 4 := e34
  have hs3 (i : Fin 2) : IsStationary (K i (3, 0)).isFrame (fun y => (K i (3, 0)).vector (m y) y)
      (fun _ => (r • (K i (3, 0)).field, 0)) (oppositeField (z i 1)) :=
    (isStationary_datum_iff (hX i)
      ((hXf i (ψ 0 1)).1.trans (congrArg (fun p : ℝ => fun k y => -(K i (p, 0)).frame k y) e23'))
      ((hXr i (ψ 0 1) ((hψ 0).2.1 1)).1.trans
        (congrArg (fun p : ℝ => r • (K i (p, 0)).field) e23'))).1
          ((hz i).1 1 ⟨zero_le_one, le_rfl⟩).2.1.1.toIsStationary
  have hs3' (i : Fin 2) : IsStationary ((X i).isLocalFrameOn (τ' 0)) ((X i).datum (τ' 0)).field
      ((X i).datum (τ' 0)).perturbation (z i 1) :=
    (isStationary_datum_iff (hX i)
      ((hXf i 0).2.trans (congrArg (fun p : ℝ => fun k y => -(K i (p, 0)).frame k y) (add_zero 3)))
      ((hXr i 0 ⟨le_rfl, zero_le_one⟩).2.trans
        (congrArg (fun p : ℝ => r • (K i (p, 0)).field) (add_zero 3)))).2 (hs3 i)
  have hA : N.IsArrivedEnd s m r C δ₁ (K 0 (3, 0)) Z (t (γ 0 (1 : unitInterval))).term (X₁ 0)
      (oppositeField (z 0 (1 : unitInterval))) (x 1) (a 1) :=
    (hU 0 (1 : unitInterval) ⟨zero_le_one, le_rfl⟩).elim fun U hU => h0 0 (Q 0)
      (γ 0 (0 : unitInterval)) (γ 0 (1 : unitInterval)) (t (γ 0 (0 : unitInterval))).term
      (t (γ 0 (1 : unitInterval))).term _ (x 0) (x 1) (a 0) (a 1) U
      (hQ.direction_eq 0) (t (γ 0 (0 : unitInterval))).isInvertible_line
      (t (γ 0 (1 : unitInterval))).isInvertible_line (hC₀ 0 (Q 0) (hψ 0).2.2.2.2.1 (hψ 0).1 (hQ2 0)
        (hQ.direction_eq 0) (hQ.form_eq 0) (.inl (hψ 0).2.2.1) (.inr (hψ 0).2.2.2.1)) hp
      ((congrArg (fun p : ℝ => N.IsOwnEnd m r (K 0 (p, 0)) (t (γ 0 (1 : unitInterval))).term
        (oppositeField (z 0 (1 : unitInterval))) (x 1) (a 1)) e23).mp (ho 1))
      ((hβ 1).1.trans (hβ 0).1.symm) (hβ 1).2.1 (hβ 1).2.2 (hs3 0) hU
  have hA' : N.IsArrivedEnd s m r C δ₁ (K 1 (3, 0)) Z (t' (γ 0 (1 : unitInterval))).term (X₁ 1)
      (oppositeField (z 1 (1 : unitInterval))) (x' 1) (a' 1) :=
    (hU 1 (1 : unitInterval) ⟨zero_le_one, le_rfl⟩).elim fun U hU => h0 1 (Q 1)
      (γ 0 (0 : unitInterval)) (γ 0 (1 : unitInterval)) (t' (γ 0 (0 : unitInterval))).term
      (t' (γ 0 (1 : unitInterval))).term _ (x' 0) (x' 1) (a' 0) (a' 1) U
      (hQ.direction_eq 1) (t' (γ 0 (0 : unitInterval))).isInvertible_line
      (t' (γ 0 (1 : unitInterval))).isInvertible_line (hC₀ 1 (Q 1) (hψ 0).2.2.2.2.1 (hψ 0).1 (hQ2 1)
        (hQ.direction_eq 1) (hQ.form_eq 1) (.inl (hψ 0).2.2.1) (.inr (hψ 0).2.2.2.1)) hp'
      ((congrArg (fun p : ℝ => N.IsOwnEnd m r (K 1 (p, 0)) (t' (γ 0 (1 : unitInterval))).term
        (oppositeField (z 1 (1 : unitInterval))) (x' 1) (a' 1)) e23).mp (ho' 1))
      ((hβ' 1).1.trans (hβ' 0).1.symm) (hβ' 1).2.1 (hβ' 1).2.2 (hs3 1) hU
  -- the same ends at the beginning of the second leg
  refine (exists_ends_of_eq (Q := Q 0) (Q' := Q 1) hγ2 (x 1) (x' 1) (a 1) (a' 1)).elim
    fun y₀ h1 => h1.elim fun y₀' h1 => h1.elim fun b h1 => h1.elim fun b' hΦ => ?_
  have h4 := hΦ (fun w x _ a _ => N.IsArrivedEnd s m r C δ₁ (K 0 (3, 0)) Z (t w).term (X₁ 0)
    (oppositeField (z 0 (1 : unitInterval))) x a) hA
  have h4' := hΦ (fun w _ x' _ a' => N.IsArrivedEnd s m r C δ₁ (K 1 (3, 0)) Z (t' w).term (X₁ 1)
    (oppositeField (z 1 (1 : unitInterval))) x' a') hA'
  have h5 := hΦ (fun w _ _ a a' => ArePartnerPaths
    (greenSum Z.green (-((Q 0).datum w).green (t w).term))
    (greenSum Z.green (-((Q 1).datum w).green (t' w).term)) (J w) (C₁ w) (a.path (Z.M / Z.r))
      (a'.path (Z.M / Z.r))) (hc.arePartnerPaths 1)
  have hb := hΦ (fun _ _ _ a _ => a.β₁ = (l 0).term Z) (hβ 1).1
  have hb' := hΦ (fun _ _ _ _ a' => a'.β₁ = (l 1).term Z) (hβ' 1).1
  -- the second leg
  refine (hR hQ hf hex (hψ 1).2.2.2.2.1 (hψ 1).1 (hψ 1).2.1 (hψ 1).2.2.1 (hψ 1).2.2.2.1 hQ3
    (ℓ := fun v => γ 1 v) (fun _ => rfl) h4.toIsOwnEnd h4'.toIsOwnEnd h5).elim fun z₃ h6 =>
    h6.elim fun z₃' h6 => h6.elim fun y h6 => h6.elim fun y' h6 => h6.elim fun b₁ h6 =>
    h6.elim fun b₁' h6 => ?_
  have hz3 := h6.1
  have hz3' := h6.2.1
  have hy := h6.2.2.1
  have hy' := h6.2.2.2.1
  have h7 := h6.2.2.2.2.1
  have h7' := h6.2.2.2.2.2.1
  have h8 := h6.2.2.2.2.2.2
  clear h6
  subst hy hy'
  have h3z : z₃ 0 = z 0 (1 : unitInterval) := hz3.trans (oppositeField_oppositeField _)
  have h3z' : z₃' 0 = z 1 (1 : unitInterval) := hz3'.trans (oppositeField_oppositeField _)
  -- its last stop
  have hB : N.IsArrivedEnd s m r C' δ₁ (K 0 (4, 0)) Z (t (γ 1 (1 : unitInterval))).term (X₂ 0)
      (reverseField (fun _ => z₃ 1) 0) (y 1) b₁ :=
    h7.isArrivedEnd (congrArg (fun p : ℝ => K 0 (p, 0)) e33)
      (congrArg (fun p : ℝ => K 0 (p, 0)) e34) (hQ.direction_eq 0)
      (fun v => (t (γ 1 v)).isInvertible_line) (h3 0)
      ((congrArg (fun q => N.IsArrivedEnd s m r C δ₁ (K 0 (3, 0)) Z
        (t (γ 1 (0 : unitInterval))).term (X₁ 0) q (y 0) b)
          (congrArg oppositeField h3z).symm).mp h4)
  have hB' : N.IsArrivedEnd s m r C' δ₁ (K 1 (4, 0)) Z (t' (γ 1 (1 : unitInterval))).term (X₂ 1)
      (reverseField (fun _ => z₃' 1) 0) (y' 1) b₁' :=
    h7'.isArrivedEnd (congrArg (fun p : ℝ => K 1 (p, 0)) e33)
      (congrArg (fun p : ℝ => K 1 (p, 0)) e34) (hQ.direction_eq 1)
      (fun v => (t' (γ 1 v)).isInvertible_line) (h3 1)
      ((congrArg (fun q => N.IsArrivedEnd s m r C δ₁ (K 1 (3, 0)) Z
        (t' (γ 1 (0 : unitInterval))).term (X₁ 1) q (y' 0) b')
          (congrArg oppositeField h3z').symm).mp h4')
  -- its monopoles
  have hM0 := hM 0 (hψ 1).1 (hψ 1).2.1 (hψ 1).2.2.1 h7
    (h3z.symm ▸ ((hz 0).1 1 ⟨zero_le_one, le_rfl⟩).1) (X 0) τ' (hX 0) hτ' (fun t => (hXf 0 t).2)
    (fun t ht => (hXr 0 t ht).2) (h3z.symm ▸ hs3' 0)
  have hM1 := hM 1 (hψ 1).1 (hψ 1).2.1 (hψ 1).2.2.1 h7'
    (h3z'.symm ▸ ((hz 1).1 1 ⟨zero_le_one, le_rfl⟩).1) (X 1) τ' (hX 1) hτ' (fun t => (hXf 1 t).2)
    (fun t ht => (hXr 1 t ht).2) (h3z'.symm ▸ hs3' 1)
  -- the degree
  refine ((hz 1).exists_forall_hasDegree_of_frame_eq (hτ.comp (hψ 0).1) (Q := Q 1)
    (γ := fun v : unitInterval => γ 0 v) (fun v => (hXf 1 (ψ 0 v)).1.trans (hQ2 1 v).symm)
    ((hX 1).trans (hQ.direction_eq 1).symm)).elim fun i' hi' => ?_
  refine (hM1.exists_forall_hasDegree_of_frame_eq (hτ'.comp (hψ 1).1) (Q := Q 1)
    (γ := fun v : unitInterval => γ 1 v) (fun v => (hXf 1 (ψ 1 v)).2.trans (hQ3 v 1).symm)
    ((hX 1).trans (hQ.direction_eq 1).symm)).elim fun i hi => ?_
  have hii : i' = i := by
    have h1 : ((Q 1).datum (γ 1 (0 : unitInterval))).HasDegree (z₃' 0) i' :=
      h3z'.symm ▸ hγ2 ▸ hi' 1
    exact SliceDatum.HasDegree.eq h1 (hi 0)
  subst hii
  -- the static ends at both stops
  have hR2 : N.RepresentEnds Ω n₀ s m r Z (t (γ 0 (0 : unitInterval))).term
      (t' (γ 0 (0 : unitInterval))).term (J (γ 0 (0 : unitInterval))) (C₁ (γ 0 (0 : unitInterval)))
      (l 0).1.1 (l 1).1.1 i' (l 0) (l 1) (x 0) (x' 0) ((a 0).path (Z.M / Z.r))
        ((a' 0).path (Z.M / Z.r)) :=
    AlignedField.StripLabel.IsPath.representEnds (b := Z.toStripBounds) hp hp' (hl 0) (hl 1)
      ((congrArg (fun q => ((Q 1).datum (γ 0 (0 : unitInterval))).HasDegree q i') (hz0 1)).mp
        (hi' 0))
      (arePartnerPaths_besideStrip (hf.isSymmetric _) (hf.isSymmetric' _) (hc.arePartnerPaths 0))
  have hf4 (i : Fin 2) : (X i).frame (τ' (ψ 1 1)) = fun k y => -(e i).1.1.1.frame k y :=
    (hXf i _).2.trans ((congrArg (fun p : ℝ => fun k y => -(K i (p, 0)).frame k y) e34').trans
      (congrArg (fun f k y => -f k y) (he i).2.2.2.1.symm))
  have hr4 (i : Fin 2) : (X i).form (τ' (ψ 1 1)) = r • (e i).1.1.1.field :=
    (hXr i _ ((hψ 1).2.1 1)).2.trans ((congrArg (fun p : ℝ => r • (K i (p, 0)).field) e34').trans
      (congrArg (fun f => r • f) (he i).2.2.2.2.symm))
  have hR4 : N.RepresentEnds Ω n₀ s m r Z (t (γ 1 (1 : unitInterval))).term
      (t' (γ 1 (1 : unitInterval))).term (J (γ 1 (1 : unitInterval))) (C₁ (γ 1 (1 : unitInterval)))
      (e 0).1.1 (e 1).1.1 i' (l 0) (l 1) (y 1) (y' 1) (b₁.path (Z.M / Z.r))
        (b₁'.path (Z.M / Z.r)) :=
    AlignedField.representEnds_of_isCarriedEnd (M := swapMatrix (j 0) (j 1))
      (fun _ _ h => isLeft_eq_of_swapMatrix_ne_zero hj h) (swapMatrix_mul_transpose _ _)
      (D := fun i => K i (4, 0)) hl he hE hQ.direction_eq (hf.isSymmetric _) (hf.isSymmetric' _)
      (hex (γ 1 (1 : unitInterval))) hB (h7.β₁_eq.trans hb) hB' (h7'.β₁_eq.trans hb')
      (exists_gaugeField_eq_reverseField hM0 ⟨zero_le_one, le_rfl⟩ (hX 0) (hf4 0) (hr4 0) (hst 0).1
        (hst 0).2)
      (exists_gaugeField_eq_reverseField hM1 ⟨zero_le_one, le_rfl⟩ (hX 1) (hf4 1) (hr4 1) (hst 1).1
        (hst 1).2)
      ((congrArg (fun q => ((Q 1).datum (γ 1 (1 : unitInterval))).HasDegree q i')
        (oppositeField_oppositeField (z₃' 1)).symm).mp (hi 1)) h8.arePartnerPaths
  have h9 : DataPath.AreAgreeingEnds Z.green t t' J C₁ f (fun v => γ 1 v) ((l 0).term Z)
      ((l 1).term Z) y y' (b.path (Z.M / Z.r)) (b'.path (Z.M / Z.r)) (b₁.path (Z.M / Z.r))
        (b₁'.path (Z.M / Z.r)) :=
    (congrArg₂ (fun b₀ b₀' => DataPath.AreAgreeingEnds Z.green t t' J C₁ f (fun v => γ 1 v) b₀ b₀'
      y y' (b.path (Z.M / Z.r)) (b'.path (Z.M / Z.r)) (b₁.path (Z.M / Z.r))
        (b₁'.path (Z.M / Z.r))) hb hb').mp h8
  exact AlignedField.hasCopyLegEnds_of_isCarriedEnd (κ := Z.M / Z.r) (k := l 0) (k' := l 1)
    (i := i') (z := z) (z' := ![z₃, z₃']) (ℓ := fun v => γ 0 v) (ℓ' := fun v => γ 1 v)
    (fun n => hlab n ▸ hz n) (fun v => (ho v).isLimitAt_form (hXr 0 _ ((hψ 0).2.1 v)).1)
    (fun v => (ho' v).isLimitAt_form (hXr 1 _ ((hψ 0).2.1 v)).1) hc hR2 hΦ
    (Fin.forall_fin_two.2 ⟨hlab 0 ▸ hM0, hlab 1 ▸ hM1⟩) (fun v => (hXr 0 _ ((hψ 1).2.1 v)).2)
    (fun v => (hXr 1 _ ((hψ 1).2.1 v)).2) h7 h7' h9 hR4

end SeibergWitten.HeegaardPlug
