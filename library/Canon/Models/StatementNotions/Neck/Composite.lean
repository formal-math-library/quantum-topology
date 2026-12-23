/-
Values of composite diagrams as linear functions of the label of the ball they are composed at.
-/
import Canon.Models.StatementNotions.DotSlide.Composite
import Canon.Lemmas.Lasagna.Cutting.Diagram
import Canon.Lemmas.Lasagna.TwoHandle.KhR.CapValue

/-!
# Composites

The value of a diagram is linear in the label of its first ball, so the value of a composite is a
linear function of that of the inserted diagram.  A part of a diagram in a ball whose sphere the
surface misses, with a value that is a multiple of the empty diagram, may be taken out.

## Main definitions and results

* `StatementNotions.feed`: the linear function of the first label.
* `StatementNotions.feed_value`: the value of a composite.
* `StatementNotions.exists_split_off`: taking out a part with a scalar value.
* `StatementNotions.exists_insertion_dotted_inner`, `StatementNotions.exists_insertion_dotted_outer`:
  dots of the two parts of a composite.
-/

open scoped Manifold ContDiff Topology DirectSum
open Lasagna Set Metric

noncomputable section

namespace StatementNotions

variable {R : Type} [CommRing R] {N : ℕ} {κ κ₁ κ₂ : Type} [Fintype κ] [LinearOrder κ]
  [Fintype κ₁] [LinearOrder κ₁] [Fintype κ₂] [LinearOrder κ₂] {L : κ → SphereLink}
  {L₁ : κ₁ → SphereLink} {L₂ : κ₂ → SphereLink} {K T : SphereLink}

variable (A : Theory.{0} R N)

/-- The value of a diagram as a linear function of the label of its ball `none`. -/
def feed (D₂ : Diagram (fun i : Option κ => i.elim K L) T) (d : κ → ℤ × ℤ)
    (v : ∀ i, A.space (L i) (d i)) : (⨁ q, A.space K q) →ₗ[R] ⨁ q, A.space T q :=
  letI := optionOrder κ
  DirectSum.toModule R (ℤ × ℤ) _ fun p =>
    (DirectSum.lof R (ℤ × ℤ) (fun q => A.space T q)
        (D₂.surface.degree N fun i : Option κ => i.elim p d)).comp
      ((A.evaluate D₂ fun i : Option κ => i.elim p d).toLinearMap
        (fun i => match i with
          | none => 0
          | some j => v j) none)

theorem feed_of (D₂ : Diagram (fun i : Option κ => i.elim K L) T) (d : κ → ℤ × ℤ)
    (v : ∀ i, A.space (L i) (d i)) (p : ℤ × ℤ) (z : A.space K p) :
    letI := optionOrder κ
    feed A D₂ d v (DirectSum.of (fun q => A.space K q) p z) =
      DirectSum.of (fun q => A.space T q) (D₂.surface.degree N fun i : Option κ => i.elim p d)
        (A.evaluate D₂ (fun i : Option κ => i.elim p d) fun i => match i with
          | none => z
          | some j => v j) := by
  let _ := optionOrder κ
  rw [← DirectSum.lof_eq_of R, feed, DirectSum.toModule_lof]
  show DirectSum.lof R (ℤ × ℤ) (fun q => A.space T q) _
    (A.evaluate D₂ (fun i : Option κ => i.elim p d) (Function.update _ none z)) = _
  refine congrArg _ (congrArg _ (funext fun i => ?_))
  rcases i with _ | j
  · exact Function.update_self _ _ _
  · exact Function.update_of_ne (Option.some_ne_none j) _ _

/-- **The value of a composite.** -/
theorem feed_value (D₁ : Diagram L₁ K) (D₂ : Diagram (fun i : Option κ => i.elim K L) T)
    (D : Diagram (Sum.elim L₁ L) T) (h : IsInsertion D₁ D₂.ball D₂.surface D.ball D.surface)
    (d₁ : κ₁ → ℤ × ℤ) (d : κ → ℤ × ℤ) (w : ∀ i, A.space (Sum.elim L₁ L i) (Sum.elim d₁ d i)) :
    letI := sumOrder κ₁ κ
    DirectSum.of (fun q => A.space T q) (D.surface.degree N (Sum.elim d₁ d))
        (A.evaluate D (Sum.elim d₁ d) w) =
      feed A D₂ d (fun j => w (.inr j)) (DirectSum.of (fun q => A.space K q)
        (D₁.surface.degree N d₁) (A.evaluate D₁ d₁ fun j => w (.inl j))) := by
  refine Eq.trans ?_ (feed_of A D₂ d _ _ _).symm
  convert A.evaluate_comp' D₁ D₂ D h d₁ d (fun j => w (.inl j)) (fun j => w (.inr j)) using 2
  all_goals congr 1
  all_goals funext i
  all_goals rcases i with _ | _ <;> rfl

/-- The value of a composite whose inserted diagram has no balls. -/
theorem feed_value_outer (D₁ : Diagram (fun e : Empty => e.elim) K)
    (D₂ : Diagram (fun i : Option κ => i.elim K L) T) (D : Diagram L T)
    (h : IsInsertion D₁ D₂.ball D₂.surface (Sum.elim (fun e : Empty => e.elim) D.ball) D.surface)
    (d : κ → ℤ × ℤ) (v : ∀ i, A.space (L i) (d i)) :
    DirectSum.of (fun q => A.space T q) (D.surface.degree N d) (A.evaluate D d v) =
      feed A D₂ d v (DirectSum.of (fun q => A.space K q)
        (D₁.surface.degree N fun e : Empty => e.elim)
        (A.evaluate D₁ (fun e : Empty => e.elim) fun e => e.elim)) := by
  rw [feed_of A]
  refine (A.of_evaluate_eq_of_insertion_outer D₁ D₂ D h d v).trans ?_
  congr 2

omit [Fintype κ] [LinearOrder κ] in
/-- A ball with the empty link may be forgotten. -/
theorem exists_forget [Finite κ] (D₂ : Diagram (fun i : Option κ => i.elim emptySphereLink L) T) :
    ∃ D₃ : Diagram L T, (∀ i, D₃.ball i = D₂.ball (some i)) ∧ D₃.surface = D₂.surface ∧
      IsInsertion Diagram.noBalls D₂.ball D₂.surface (Sum.elim (fun e : Empty => e.elim) D₃.ball)
        D₃.surface := by
  refine ⟨{
    ball := fun i => D₂.ball (some i)
    surface := D₂.surface
    disjoint' := fun i j h => D₂.disjoint' fun e => h (Option.some_injective _ e)
    inter_image' := fun i => D₂.inter_image' (some i)
    crosses' := fun i => D₂.crosses' (some i)
    image_subset' := fun i => D₂.image_subset' (some i)
    carrier_subset' := D₂.carrier_subset'
    crosses_standard' := D₂.crosses_standard'
    boundary_eq' := ?_ }, fun _ => rfl, rfl,
    fun e => e.elim, fun j p _ => rfl, ?_, ?_, ?_⟩
  · rw [D₂.boundary_eq', iUnion_option]
    simp [OrientedFramedLink.empty, OrientedFramedLink.carrier]
  all_goals simp [Diagram.noBalls, Surface.empty]

/-- **A part with a scalar value may be taken out.** -/
theorem exists_split_off (A : Theory.{0} R N) (D : Diagram (Sum.elim L₁ L₂) T)
    (β : Ball (Manifold.Orientation.euclidean 4)) (hβ : β.image ⊆ Metric.ball 0 1)
    (hin : ∀ j, (D.ball (.inl j)).image ⊆ β.toFun '' Metric.ball 0 1)
    (hout : ∀ i, Disjoint (D.ball (.inr i)).image β.image)
    (hS : ∀ p, β.sphereMap p ∉ D.surface.carrier) :
    ∃ (D₁ : Diagram L₁ emptySphereLink) (D₃ : Diagram L₂ T),
      (∀ j, ∀ p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1,
        (D.ball (.inl j)).toFun p = β.toFun ((D₁.ball j).toFun p)) ∧
      β.toFun '' D₁.surface.carrier = D.surface.carrier ∩ β.image ∧
      (∀ i, D₃.ball i = D.ball (.inr i)) ∧
      D₃.surface.carrier = D.surface.carrier \ β.toFun '' Metric.ball 0 1 ∧
      D₃.surface.frames =
        {q | q ∈ D.surface.frames ∧ q.1.proj ∉ β.toFun '' Metric.ball 0 1} ∧
      D₃.surface.normal = {v | v ∈ D.surface.normal ∧ v.proj ∉ β.toFun '' Metric.ball 0 1} ∧
      ∀ (d₁ : κ₁ → ℤ × ℤ) (d₂ : κ₂ → ℤ × ℤ)
        (w : ∀ i, A.space (Sum.elim L₁ L₂ i) (Sum.elim d₁ d₂ i)) (c : R),
        DirectSum.of (fun q => A.space emptySphereLink q) (D₁.surface.degree N d₁)
            (A.evaluate D₁ d₁ fun j => w (.inl j)) = c • A.unitClass →
        letI := sumOrder κ₁ κ₂
        DirectSum.of (fun q => A.space T q) (D.surface.degree N (Sum.elim d₁ d₂))
            (A.evaluate D (Sum.elim d₁ d₂) w) =
          c • DirectSum.of (fun q => A.space T q) (D₃.surface.degree N d₂)
            (A.evaluate D₃ d₂ fun j => w (.inr j)) := by
  have hcross : D.surface.Crosses β emptySphereLink := by
    refine ⟨?_, fun v hv => hv.elim, by simp [OrientedFramedLink.empty]⟩
    rw [show emptySphereLink.carrier = ∅ by
      simp [OrientedFramedLink.empty, OrientedFramedLink.carrier], image_empty]
    exact eq_empty_of_forall_notMem fun x ⟨hx, p, e⟩ => hS p (e ▸ hx)
  obtain ⟨D₁, D₂, hins, hnone, hsome, hc₂, hf₂, hn₂, hc₁, -, -⟩ :=
    D.exists_insertion_of_crosses β emptySphereLink hβ hin hout hcross
  obtain ⟨D₃, hb₃, hS₃, hins₃⟩ := exists_forget D₂
  refine ⟨D₁, D₃, fun j p hp => hnone ▸ hins.1 j p hp, hc₁, fun i => (hb₃ i).trans (hsome i),
    hS₃ ▸ hc₂, hS₃ ▸ hf₂, hS₃ ▸ hn₂, fun d₁ d₂ w c hv => ?_⟩
  refine (feed_value A D₁ D₂ D hins d₁ d₂ w).trans ?_
  rw [hv, map_smul]
  exact congrArg (c • ·) (feed_value_outer A Diagram.noBalls D₂ D₃ hins₃ d₂ _).symm

omit [LinearOrder κ₁] [LinearOrder κ₂] in
/-- **A dot of the inserted diagram**, with the composite numbered as a composite. -/
theorem exists_insertion_dotted_inner {D₁ : Diagram L₁ K}
    {D₂ : Diagram (fun i : Option κ₂ => i.elim K L₂) T} {D : Diagram (Sum.elim L₁ L₂) T}
    {F₁ : Diagram (fun b : Option κ₁ => b.elim roundUnknot L₁) K}
    (hins : IsInsertion D₁ D₂.ball D₂.surface D.ball D.surface) (h : D₁.IsDottedOn F₁) :
    ∃ (F : Diagram (fun b : Option (κ₁ ⊕ κ₂) => b.elim roundUnknot (Sum.elim L₁ L₂)) T)
      (G : Diagram (Sum.elim (fun b : Option κ₁ => b.elim roundUnknot L₁) L₂) T),
      D.IsDottedOn F ∧
      EqOn (F.ball none).toFun ((D₂.ball none).toFun ∘ (F₁.ball none).toFun) (closedBall 0 1) ∧
      (∀ i, G.ball i = F.ball (DotSlide.dotFirst κ₁ κ₂ i)) ∧ G.surface = F.surface ∧
      IsInsertion F₁ D₂.ball D₂.surface G.ball G.surface := by
  obtain ⟨F, hF, hb⟩ := Diagram.exists_isDottedOn_inner hins h
  obtain ⟨G, hGb, hGS⟩ := F.exists_rename
    (L' := Sum.elim (fun b : Option κ₁ => b.elim roundUnknot L₁) L₂) (DotSlide.dotFirst κ₁ κ₂)
    (by rintro ((_ | a) | b) <;> rfl)
  refine ⟨F, G, hF, hb, hGb, hGS, ?_, fun j y hy => ?_, ?_⟩
  · rintro (_ | j) y hy <;> rw [hGb]
    · exact hb hy
    · refine (hF.ball_eq (.inl j) hy).trans ((hins.1 j y hy).trans ?_)
      rw [h.ball_eq j hy]
  · rw [hGb]
    exact (hF.ball_eq (.inr j) hy).trans (hins.2.1 j y hy)
  · rw [hGS]
    exact DotSlide.isUnionAlong_dot hins.2.2 (fun x hx => DotSlide.notMem_image_ball hx none)
      h hF hb

omit [LinearOrder κ₁] [LinearOrder κ₂] in
/-- **A dot of the outer diagram**, with the composite numbered as a composite; the outer diagram
with its dot numbered after the ball of the composition is given. -/
theorem exists_insertion_dotted_outer {D₁ : Diagram L₁ K}
    {D₂ : Diagram (fun i : Option κ₂ => i.elim K L₂) T} {D : Diagram (Sum.elim L₁ L₂) T}
    {F₂ : Diagram (fun b : Option (Option κ₂) =>
      b.elim roundUnknot fun i : Option κ₂ => i.elim K L₂) T}
    {G₂ : Diagram (fun i : Option (Option κ₂) =>
      i.elim K fun b : Option κ₂ => b.elim roundUnknot L₂) T}
    (hins : IsInsertion D₁ D₂.ball D₂.surface D.ball D.surface) (h : D₂.IsDottedOn F₂)
    (hG₂b : ∀ i, G₂.ball i = F₂.ball (DotSlide.swapDots κ₂ i)) (hG₂S : G₂.surface = F₂.surface) :
    ∃ (F : Diagram (fun b : Option (κ₁ ⊕ κ₂) => b.elim roundUnknot (Sum.elim L₁ L₂)) T)
      (G : Diagram (Sum.elim L₁ fun b : Option κ₂ => b.elim roundUnknot L₂) T),
      D.IsDottedOn F ∧ F.ball none = F₂.ball none ∧
      (∀ i, G.ball i = F.ball (DotSlide.dotSecond κ₁ κ₂ i)) ∧ G.surface = F.surface ∧
      IsInsertion D₁ G₂.ball G₂.surface G.ball G.surface := by
  obtain ⟨F, hF, hb⟩ := Diagram.exists_isDottedOn_outer hins h
  obtain ⟨G, hGb, hGS⟩ := F.exists_rename
    (L' := Sum.elim L₁ fun b : Option κ₂ => b.elim roundUnknot L₂) (DotSlide.dotSecond κ₁ κ₂)
    (by rintro (a | _ | b) <;> rfl)
  refine ⟨F, G, hF, hb, hGb, hGS, fun j y hy => ?_, ?_, ?_⟩
  · rw [hGb, hG₂b]
    refine (hF.ball_eq (.inl j) hy).trans ((hins.1 j y hy).trans (Eq.symm ?_))
    exact h.ball_eq none (ball_subset_closedBall (D₁.image_subset' j (mem_image_of_mem _ hy)))
  · rintro (_ | j) y hy <;> rw [hGb, hG₂b]
    · exact congrArg (fun φ : Ball (Manifold.Orientation.euclidean 4) => φ.toFun y) hb
    · exact (hF.ball_eq (.inr j) hy).trans ((hins.2.1 j y hy).trans (h.ball_eq (some j) hy).symm)
  · rw [hGS, hG₂b, hG₂S]
    exact DotSlide.isUnionAlong_outer hins h hF fun y _ =>
      congrArg (fun φ : Ball (Manifold.Orientation.euclidean 4) => φ.toFun y) hb

/-- Renaming a single ball costs nothing. -/
theorem of_evaluate_eq_of_subsingleton (A : Theory.{0} R N) [Subsingleton κ₁]
    {D : Diagram L₁ T} {D' : Diagram L₂ T} (e : κ₁ ≃ κ₂) (hb : ∀ i, D'.ball (e i) = D.ball i)
    (hS : D'.surface = D.surface) (hL : ∀ i, L₂ (e i) = L₁ i) {d : κ₁ → ℤ × ℤ}
    {d' : κ₂ → ℤ × ℤ} (hd : ∀ i, d' (e i) = d i) {v : ∀ i, A.space (L₁ i) (d i)}
    {v' : ∀ i, A.space (L₂ i) (d' i)} (hv : ∀ i, HEq (v' (e i)) (v i)) :
    DirectSum.of (fun q => A.space T q) (D'.surface.degree N d') (A.evaluate D' d' v') =
      DirectSum.of (fun q => A.space T q) (D.surface.degree N d) (A.evaluate D d v) := by
  rw [A.of_evaluate_eq_of_renamed D D' e (fun i y _ => by rw [hb])
    ⟨by rw [hS], by rw [hS], by rw [hS]⟩ hL hd hv,
    koszulSign_of_strictMono fun i j h => absurd (Subsingleton.elim i j) h.ne]
  simp

end StatementNotions

end
