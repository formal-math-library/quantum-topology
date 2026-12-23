/-
The maps of diagrams with one ball and a dot, and their composites.
-/
import Canon.Models.StatementNotions.DotSlide.Composite
import Canon.Models.StatementNotions.Shapes.Compose

/-!
# Maps of dotted diagrams

A diagram with one ball, dotted, gives for a label of the dot a linear map between the homologies
of all bidegrees, and a diagram dotted twice one for two labels.  Composites with dotless diagrams
are dotted diagrams, and the composite of two dotted ones is a diagram dotted twice.

## Main definitions and results

* `Lasagna.Theory.dotMap A E x`: the map of a dotted diagram.
* `Lasagna.Theory.twoDotMap A Q x y`: the map of a diagram dotted twice.
* `Lasagna.Theory.exists_dotMap_inner`, `Lasagna.Theory.exists_dotMap_outer`: composites.
* `Lasagna.Theory.exists_twoDotMap`: the composite of two dotted diagrams.
-/

open scoped Manifold ContDiff DirectSum
open Metric Set Function

noncomputable section

namespace Lasagna

attribute [local instance] optionOrder

/-- The space `ℝ⁴` of the diagrams. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

variable {R : Type} [CommRing R] {N : ℕ} {K K' K'' : SphereLink} {p p' : ℤ × ℤ}

/-- The map of a dotted diagram with one ball on all bidegrees together, for a label of the
dot. -/
def Theory.dotMap (A : Theory.{0} R N)
    (E : Diagram (fun b : Option Unit => b.elim roundUnknot fun _ => K) K')
    (x : A.space roundUnknot p) : (⨁ d, A.space K d) →ₗ[R] ⨁ d, A.space K' d :=
  DirectSum.toModule R (ℤ × ℤ) _ fun d =>
    (DirectSum.lof R (ℤ × ℤ) (fun q => A.space K' q)
        (E.surface.degree N fun b : Option Unit => b.elim p fun _ => d)).comp
      ((A.evaluate E fun b : Option Unit => b.elim p fun _ => d).toLinearMap
        (fun b => match b with
          | none => x
          | some () => 0) (some ()))

/-- The map on a homogeneous label. -/
theorem Theory.dotMap_of (A : Theory.{0} R N)
    (E : Diagram (fun b : Option Unit => b.elim roundUnknot fun _ => K) K')
    (x : A.space roundUnknot p) (d : ℤ × ℤ) (v : A.space K d) :
    A.dotMap E x (DirectSum.of (fun q => A.space K q) d v) =
      DirectSum.of (fun q => A.space K' q)
        (E.surface.degree N fun b : Option Unit => b.elim p fun _ => d)
        (A.evaluate E (fun b : Option Unit => b.elim p fun _ => d) fun b => match b with
          | none => x
          | some () => v) := by
  rw [Theory.dotMap, ← DirectSum.lof_eq_of R]
  refine (DirectSum.toModule_lof (M := fun q => A.space K q) R d v).trans ?_
  refine congrArg (fun w => DirectSum.of (fun q => A.space K' q) _
      (A.evaluate E (fun b : Option Unit => b.elim p fun _ => d) w))
    (funext fun b => ?_)
  rcases b with _ | ⟨⟩
  · exact update_of_ne (by simp) _ _
  · exact update_self _ _ _

/-- The map of a diagram dotted twice, for labels of the two dots: the outer one first. -/
def Theory.twoDotMap (A : Theory.{0} R N)
    (Q : Diagram (fun b : Option (Option Unit) =>
      b.elim roundUnknot fun c : Option Unit => c.elim roundUnknot fun _ => K) K')
    (x : A.space roundUnknot p) (y : A.space roundUnknot p') :
    (⨁ d, A.space K d) →ₗ[R] ⨁ d, A.space K' d :=
  DirectSum.toModule R (ℤ × ℤ) _ fun d =>
    (DirectSum.lof R (ℤ × ℤ) (fun q => A.space K' q)
        (Q.surface.degree N fun b : Option (Option Unit) =>
          b.elim p fun c : Option Unit => c.elim p' fun _ => d)).comp
      ((A.evaluate Q fun b : Option (Option Unit) =>
          b.elim p fun c : Option Unit => c.elim p' fun _ => d).toLinearMap
        (fun b => match b with
          | none => x
          | some none => y
          | some (some ()) => 0) (some (some ())))

/-- The map of a diagram dotted twice on a homogeneous label. -/
theorem Theory.twoDotMap_of (A : Theory.{0} R N)
    (Q : Diagram (fun b : Option (Option Unit) =>
      b.elim roundUnknot fun c : Option Unit => c.elim roundUnknot fun _ => K) K')
    (x : A.space roundUnknot p) (y : A.space roundUnknot p') (d : ℤ × ℤ) (v : A.space K d) :
    A.twoDotMap Q x y (DirectSum.of (fun q => A.space K q) d v) =
      DirectSum.of (fun q => A.space K' q)
        (Q.surface.degree N fun b : Option (Option Unit) =>
          b.elim p fun c : Option Unit => c.elim p' fun _ => d)
        (A.evaluate Q (fun b : Option (Option Unit) =>
            b.elim p fun c : Option Unit => c.elim p' fun _ => d) fun b => match b with
          | none => x
          | some none => y
          | some (some ()) => v) := by
  rw [Theory.twoDotMap, ← DirectSum.lof_eq_of R]
  refine (DirectSum.toModule_lof (M := fun q => A.space K q) R d v).trans ?_
  refine congrArg (fun w => DirectSum.of (fun q => A.space K' q) _
      (A.evaluate Q (fun b : Option (Option Unit) =>
        b.elim p fun c : Option Unit => c.elim p' fun _ => d) w))
    (funext fun b => ?_)
  rcases b with _ | _ | ⟨⟩
  · exact update_of_ne (by simp) _ _
  · exact update_of_ne (by simp) _ _
  · exact update_self _ _ _

/-- A diagram with the same surface is dotted by the same diagrams. -/
theorem Diagram.IsDottedOn.congr {ι : Type} [Finite ι] {L : ι → SphereLink} {T : SphereLink}
    {E E' : Diagram L T} {F : Diagram (fun b : Option ι => b.elim roundUnknot L) T}
    (h : E.IsDottedOn F) (hb : ∀ i, EqOn (E.ball i).toFun (E'.ball i).toFun (closedBall 0 1))
    (hc : E'.surface.carrier = E.surface.carrier) (hf : E'.surface.frames = E.surface.frames)
    (hn : E'.surface.normal = E.surface.normal) : E'.IsDottedOn F :=
  ⟨fun i => (h.ball_eq i).trans (hb i), by rw [hc]; exact h.inter, by rw [hc]; exact h.carrier,
    by rw [hf]; exact h.frames, by rw [hn]; exact h.normal⟩

/-- The dotted order of a diagram with the empty family added is kept. -/
theorem koszulSign_optionCongr_sumEmpty {α : Type} [Fintype α] [LinearOrder α]
    (d : Option (α ⊕ Empty) → ℤ × ℤ) :
    @koszulSign _ _ _ (@optionOrder (α ⊕ Empty) (sumOrder α Empty)) _
      (Equiv.optionCongr (Equiv.sumEmpty α Empty)) d = 1 := by
  let := sumOrder α Empty
  refine koszulSign_of_strictMono ?_ d
  rintro (_ | (a | e)) (_ | (b | e')) h
  · exact absurd h (DotSlide.optionOrder_not_lt_none _)
  · exact DotSlide.optionOrder_none_lt _
  · exact e'.elim
  · exact absurd h (DotSlide.optionOrder_not_lt_none _)
  · exact DotSlide.optionOrder_some_lt_iff.2
      (Sum.lex_inl_inl.1 (DotSlide.sumOrder_lt_iff.1 (DotSlide.optionOrder_some_lt_iff.1 h)))
  · exact e'.elim
  all_goals exact e.elim

/-- The order of a dot before the only ball is kept. -/
theorem koszulSign_optionCongr_ofUnique (d : Option (Option Empty) → ℤ × ℤ) :
    koszulSign (Equiv.optionCongr (Equiv.ofUnique (Option Empty) Unit)) d = 1 := by
  refine koszulSign_of_strictMono ?_ d
  rintro (_ | _ | e) (_ | _ | e') h
  · exact absurd h (lt_irrefl _)
  · exact DotSlide.optionOrder_none_lt _
  · exact e'.elim
  · exact absurd h (DotSlide.optionOrder_not_lt_none _)
  · exact absurd h (lt_irrefl _)
  · exact e'.elim
  all_goals exact e.elim

variable {D₁ : Diagram (fun _ : Unit => K) K'} {D₂ : Diagram (fun _ : Unit => K') K''}
  {D : Diagram (fun _ : Unit => K) K''}

/-- **Dotless after dotted.**  A dot of the inner of two diagrams is a dot of the composite, and
the map of the composite is the composite map. -/
theorem Theory.exists_dotMap_inner (A : Theory.{0} R N)
    (hins : IsInsertion D₁ D₂.asOption.ball D₂.asOption.surface D.asSum.ball D.asSum.surface)
    {F₁ : Diagram (fun b : Option Unit => b.elim roundUnknot fun _ => K) K'}
    (h : D₁.IsDottedOn F₁) :
    ∃ F : Diagram (fun b : Option Unit => b.elim roundUnknot fun _ => K) K'', D.IsDottedOn F ∧
      EqOn (F.ball none).toFun ((D₂.ball ()).toFun ∘ (F₁.ball none).toFun) (closedBall 0 1) ∧
      ∀ {p : ℤ × ℤ} (x : A.space roundUnknot p),
        A.totalMap D₂ ∘ₗ A.dotMap F₁ x = A.dotMap F x := by
  let := sumOrder Unit Empty
  obtain ⟨G, hG, hGb⟩ := Diagram.exists_isDottedOn_inner hins h
  obtain ⟨F, hFb, hFS⟩ := G.exists_rename
    (L' := fun b : Option Unit => b.elim roundUnknot fun _ => K)
    (Equiv.optionCongr (Equiv.sumEmpty Unit Empty)).symm (by rintro (_ | ⟨⟩) <;> rfl)
  refine ⟨F, ⟨fun i => ?_, ?_, ?_, ?_, ?_⟩, ?_, fun {p} x => ?_⟩
  · rw [hFb]; exact hG.ball_eq (.inl i)
  · rw [hFb]; exact hG.inter
  · rw [hFS, hFb]; exact hG.carrier
  · rw [hFS, hFb]; exact hG.frames
  · rw [hFS, hFb]; exact hG.normal
  · rw [hFb]; exact hGb
  refine DirectSum.linearMap_ext R fun d => LinearMap.ext fun v => ?_
  simp only [LinearMap.comp_apply, DirectSum.lof_eq_of, Theory.dotMap_of, Theory.totalMap_of]
  have key := A.of_evaluate_eq_of_dot_inner hins h hG hGb x (d₁ := fun _ => d) (fun _ => v)
    (d₂ := fun e : Empty => e.elim) fun e => e.elim
  have : Subsingleton (Option Empty) := (Equiv.ofUnique (Option Empty) Unit).subsingleton
  refine Eq.trans ?_ ((A.of_evaluate_eq_of_renamed G F
    (Equiv.optionCongr (Equiv.sumEmpty Unit Empty))
    (fun b y _ => by rw [hFb]; rcases b with _ | (⟨⟩ | e) <;> first | rfl | exact e.elim)
    ⟨by rw [hFS], by rw [hFS], by rw [hFS]⟩ ?_ ?_ ?_).trans
      (by rw [koszulSign_optionCongr_sumEmpty, Units.val_one, one_smul, key])).symm
  · refine (A.of_evaluate_eq_of_same D₂ D₂.asOption (Equiv.ofUnique Unit (Option Empty))
      (fun i => match i with | none => rfl) rfl rfl
      (F₁.surface.degree N fun b : Option Unit => b.elim p fun _ => d)
      (A.evaluate F₁ (fun b : Option Unit => b.elim p fun _ => d) fun b => match b with
        | none => x
        | some () => v)
      (d := fun i : Option Empty =>
        i.elim (F₁.surface.degree N fun b : Option Unit => b.elim p fun _ => d) fun e => e.elim)
      (v := fun i => match i with
        | none => A.evaluate F₁ (fun b : Option Unit => b.elim p fun _ => d) fun b => match b with
          | none => x
          | some () => v) rfl HEq.rfl).symm.trans ?_
    congr 2
    funext i
    rcases i with _ | e
    · refine congrArg (A.evaluate F₁ fun b : Option Unit => b.elim p fun _ => d)
        (funext fun b => ?_)
      rcases b with _ | ⟨⟩ <;> rfl
    · exact e.elim
  · rintro (_ | (⟨⟩ | e)) <;> first | rfl | exact e.elim
  · rintro (_ | (⟨⟩ | e)) <;> first | rfl | exact e.elim
  · rintro (_ | (⟨⟩ | e)) <;> first | exact HEq.rfl | exact e.elim

/-- **Dotted after dotless.**  A dot of the outer of two diagrams is a dot of the composite, and
for labels of even homological degree the map of the composite is the composite map. -/
theorem Theory.exists_dotMap_outer (A : Theory.{0} R N)
    (hins : IsInsertion D₁ D₂.asOption.ball D₂.asOption.surface D.asSum.ball D.asSum.surface)
    {F₂ : Diagram (fun b : Option Unit => b.elim roundUnknot fun _ => K') K''}
    (h : D₂.IsDottedOn F₂) :
    ∃ F : Diagram (fun b : Option Unit => b.elim roundUnknot fun _ => K) K'', D.IsDottedOn F ∧
      F.ball none = F₂.ball none ∧
      ∀ {p : ℤ × ℤ}, Even p.1 → ∀ x : A.space roundUnknot p,
        A.dotMap F₂ x ∘ₗ A.totalMap D₁ = A.dotMap F x := by
  let := sumOrder Unit Empty
  obtain ⟨F₂', hF₂b, hF₂S⟩ := F₂.exists_rename
    (L' := fun b : Option (Option Empty) =>
      b.elim roundUnknot fun i : Option Empty => i.elim K' fun e => e.elim)
    (Equiv.optionCongr (Equiv.ofUnique (Option Empty) Unit))
    (by rintro (_ | _ | e) <;> first | rfl | exact e.elim)
  have h' : D₂.asOption.IsDottedOn F₂' := ⟨by
      rintro (_ | e)
      · rw [hF₂b]; exact h.ball_eq ()
      · exact e.elim,
    by rw [hF₂b]; exact h.inter, by rw [hF₂S, hF₂b]; exact h.carrier,
    by rw [hF₂S, hF₂b]; exact h.frames, by rw [hF₂S, hF₂b]; exact h.normal⟩
  obtain ⟨G, hG, hGb⟩ := Diagram.exists_isDottedOn_outer hins h'
  obtain ⟨F, hFb, hFS⟩ := G.exists_rename
    (L' := fun b : Option Unit => b.elim roundUnknot fun _ => K)
    (Equiv.optionCongr (Equiv.sumEmpty Unit Empty)).symm (by rintro (_ | ⟨⟩) <;> rfl)
  refine ⟨F, ⟨fun i => ?_, ?_, ?_, ?_, ?_⟩, ?_, fun {p} hp x => ?_⟩
  · rw [hFb]; exact hG.ball_eq (.inl i)
  · rw [hFb]; exact hG.inter
  · rw [hFS, hFb]; exact hG.carrier
  · rw [hFS, hFb]; exact hG.frames
  · rw [hFS, hFb]; exact hG.normal
  · rw [hFb]; exact hGb.trans (hF₂b none)
  refine DirectSum.linearMap_ext R fun d => LinearMap.ext fun v => ?_
  simp only [LinearMap.comp_apply, DirectSum.lof_eq_of, Theory.totalMap_of, Theory.dotMap_of]
  have key := A.of_evaluate_eq_of_dot_outer hins h' hG (fun y _ => by rw [hGb]) hp x
    (d₁ := fun _ => d) (fun _ => v) (d₂ := fun e : Empty => e.elim) fun e => e.elim
  refine Eq.trans ?_ ((A.of_evaluate_eq_of_renamed G F
    (Equiv.optionCongr (Equiv.sumEmpty Unit Empty))
    (fun b y _ => by rw [hFb]; rcases b with _ | (⟨⟩ | e) <;> first | rfl | exact e.elim)
    ⟨by rw [hFS], by rw [hFS], by rw [hFS]⟩ ?_ ?_ ?_).trans
      (by rw [koszulSign_optionCongr_sumEmpty, Units.val_one, one_smul, key])).symm
  · refine ((A.of_evaluate_eq_of_renamed F₂' F₂
      (Equiv.optionCongr (Equiv.ofUnique (Option Empty) Unit))
      (fun b y _ => by rw [hF₂b]) ⟨by rw [hF₂S], by rw [hF₂S], by rw [hF₂S]⟩
      ?_ ?_ ?_).trans (by rw [koszulSign_optionCongr_ofUnique, Units.val_one, one_smul]))
    · rintro (_ | _ | e) <;> first | rfl | exact e.elim
    · rintro (_ | _ | e) <;> first | rfl | exact e.elim
    · rintro (_ | _ | e) <;> first | exact HEq.rfl | exact e.elim
  · rintro (_ | (⟨⟩ | e)) <;> first | rfl | exact e.elim
  · rintro (_ | (⟨⟩ | e)) <;> first | rfl | exact e.elim
  · rintro (_ | (⟨⟩ | e)) <;> first | exact HEq.rfl | exact e.elim

/-- **Dotted after dotted.**  For `M` the composite of `D₂` after the dotted `F₁`, the dot of `F₂`
dots `M` again, and the composite map is that of the diagram dotted twice. -/
theorem Theory.exists_twoDotMap (A : Theory.{0} R N)
    (hins : IsInsertion D₁ D₂.asOption.ball D₂.asOption.surface D.asSum.ball D.asSum.surface)
    {F₁ : Diagram (fun b : Option Unit => b.elim roundUnknot fun _ => K) K'}
    (h₁ : D₁.IsDottedOn F₁)
    {F₂ : Diagram (fun b : Option Unit => b.elim roundUnknot fun _ => K') K''}
    (h₂ : D₂.IsDottedOn F₂)
    {M : Diagram (fun b : Option Unit => b.elim roundUnknot fun _ => K) K''}
    (hM : D.IsDottedOn M)
    (hMb : EqOn (M.ball none).toFun ((D₂.ball ()).toFun ∘ (F₁.ball none).toFun) (closedBall 0 1)) :
    ∃ Q : Diagram (fun b : Option (Option Unit) =>
        b.elim roundUnknot fun c : Option Unit => c.elim roundUnknot fun _ => K) K'',
      M.IsDottedOn Q ∧ Q.ball none = F₂.ball none ∧
      ∀ {p p' : ℤ × ℤ}, Even p.1 → ∀ (x : A.space roundUnknot p) (y : A.space roundUnknot p'),
        A.dotMap F₂ x ∘ₗ A.dotMap F₁ y = A.twoDotMap Q x y := by
  let := sumOrder Unit Empty
  let := sumOrder (Option Unit) Empty
  obtain ⟨F₂', hF₂b, hF₂S⟩ := F₂.exists_rename
    (L' := fun b : Option (Option Empty) =>
      b.elim roundUnknot fun i : Option Empty => i.elim K' fun e => e.elim)
    (Equiv.optionCongr (Equiv.ofUnique (Option Empty) Unit))
    (by rintro (_ | _ | e) <;> first | rfl | exact e.elim)
  have h₂' : D₂.asOption.IsDottedOn F₂' := ⟨by
      rintro (_ | e)
      · rw [hF₂b]; exact h₂.ball_eq ()
      · exact e.elim,
    by rw [hF₂b]; exact h₂.inter, by rw [hF₂S, hF₂b]; exact h₂.carrier,
    by rw [hF₂S, hF₂b]; exact h₂.frames, by rw [hF₂S, hF₂b]; exact h₂.normal⟩
  obtain ⟨G, hGb, hGS⟩ := M.exists_rename
    (L' := Sum.elim (fun b : Option Unit => b.elim roundUnknot fun _ => K) fun e : Empty => e.elim)
    (Equiv.sumEmpty (Option Unit) Empty) (by rintro ((_ | ⟨⟩) | e) <;> first | rfl | exact e.elim)
  have hi : IsInsertion F₁ D₂.asOption.ball D₂.asOption.surface G.ball G.surface := by
    refine ⟨?_, fun j => j.elim, ?_⟩
    · rintro (_ | ⟨⟩) y hy <;> rw [hGb]
      · exact hMb hy
      · refine (hM.ball_eq () hy).trans ((hins.1 () y hy).trans ?_)
        rw [h₁.ball_eq () hy]
    · rw [hGS]
      exact DotSlide.isUnionAlong_dot hins.2.2
        (fun x hx => DotSlide.notMem_image_ball hx none) h₁ hM hMb
  obtain ⟨P, hP, hPb⟩ := Diagram.exists_isDottedOn_outer hi h₂'
  obtain ⟨Q, hQb, hQS⟩ := P.exists_rename
    (L' := fun b : Option (Option Unit) =>
      b.elim roundUnknot fun c : Option Unit => c.elim roundUnknot fun _ => K)
    (Equiv.optionCongr (Equiv.sumEmpty (Option Unit) Empty)).symm
    (by rintro (_ | _ | ⟨⟩) <;> rfl)
  refine ⟨Q, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, fun {p p'} hp x y => ?_⟩
  · rintro (_ | ⟨⟩) <;> rw [hQb] <;> intro z hz
    · exact (hP.ball_eq (.inl none) hz).trans (by rw [hGb]; rfl)
    · exact (hP.ball_eq (.inl (some ())) hz).trans (by rw [hGb]; rfl)
  · rw [hQb, ← hGS]; exact hP.inter
  · rw [hQS, hQb, ← hGS]; exact hP.carrier
  · rw [hQS, hQb, ← hGS]; exact hP.frames
  · rw [hQS, hQb, ← hGS]; exact hP.normal
  · rw [hQb]; exact hPb.trans (hF₂b none)
  refine DirectSum.linearMap_ext R fun d => LinearMap.ext fun v => ?_
  simp only [LinearMap.comp_apply, DirectSum.lof_eq_of, Theory.twoDotMap_of, Theory.dotMap_of]
  have key := A.of_evaluate_eq_of_dot_outer hi h₂' hP (fun z _ => by rw [hPb]) hp x
    (d₁ := fun b : Option Unit => b.elim p' fun _ => d)
    (fun b => match b with
      | none => y
      | some () => v) (d₂ := fun e : Empty => e.elim) fun e => e.elim
  refine Eq.trans ?_ ((A.of_evaluate_eq_of_renamed P Q
    (Equiv.optionCongr (Equiv.sumEmpty (Option Unit) Empty))
    (fun b z _ => by rw [hQb]; rcases b with _ | ((_ | ⟨⟩) | e) <;> first | rfl | exact e.elim)
    ⟨by rw [hQS], by rw [hQS], by rw [hQS]⟩ ?_ ?_ ?_).trans
      (by rw [koszulSign_optionCongr_sumEmpty, Units.val_one, one_smul, key])).symm
  · refine ((A.of_evaluate_eq_of_renamed F₂' F₂
      (Equiv.optionCongr (Equiv.ofUnique (Option Empty) Unit))
      (fun b y _ => by rw [hF₂b]) ⟨by rw [hF₂S], by rw [hF₂S], by rw [hF₂S]⟩
      ?_ ?_ ?_).trans (by rw [koszulSign_optionCongr_ofUnique, Units.val_one, one_smul]))
    · rintro (_ | _ | e) <;> first | rfl | exact e.elim
    · rintro (_ | _ | e) <;> first | rfl | exact e.elim
    · rintro (_ | _ | e) <;> first | exact HEq.rfl | exact e.elim
  · rintro (_ | (_ | ⟨⟩) | e) <;> first | rfl | exact e.elim
  · rintro (_ | (_ | ⟨⟩) | e) <;> first | rfl | exact e.elim
  · rintro (_ | (_ | ⟨⟩) | e) <;> first | exact HEq.rfl | exact e.elim

end Lasagna

end
