/-
Closed spheres with one dot, taken out of diagrams.
-/
import Canon.Models.StatementNotions.Neck.InBall

/-!
# Taking out a dotted sphere

A barrel in a ball off the rest of a diagram, with one dot, may be taken out of the diagram: in
`gl₂` homology this keeps the value.

## Main results

* `StatementNotions.of_evaluate_dotted_barrel`: the dotted barrel is taken out.
-/

open scoped Manifold ContDiff Topology DirectSum
open Lasagna Lasagna.TubeNeck Set Metric Function

noncomputable section

namespace StatementNotions

variable {k : Type} [Field k] {A : Theory.{0} k 2}
  {x : A.space roundUnknot (0, ((2 : ℕ) : ℤ) - 1)} {ι : Type} [Fintype ι] [LinearOrder ι]
  {L : ι → SphereLink} {T : SphereLink}

/-- **A barrel with one dot** in a ball may be taken out. -/
theorem of_evaluate_dotted_barrel (hA : A.HasUnlinkValues) (hx : A.IsDot x) {l : ℝ} (hl : 0 ≤ l)
    {s : ℝ} (hs : 0 < s) (hsmall : s ^ 2 * ((l + 1 / 2) ^ 2 + 9 / 25) < 1)
    {β : Ball (Manifold.Orientation.euclidean 4)} (hβ : β.image ⊆ ball 0 1) {E E₁ : Diagram L T}
    (hball : ∀ i, EqOn (E.ball i).toFun (E₁.ball i).toFun (closedBall 0 1))
    (hout : ∀ i, Disjoint (E₁.ball i).image β.image)
    (hin : E.surface.carrier ∩ β.image = β.toFun '' ((fun x => s • x) '' barrel l))
    (hc : E₁.surface.carrier = E.surface.carrier \ β.toFun '' ball 0 1)
    (hf : E₁.surface.frames = {q | q ∈ E.surface.frames ∧ q.1.proj ∉ β.toFun '' ball 0 1})
    (hn : E₁.surface.normal = {v | v ∈ E.surface.normal ∧ v.proj ∉ β.toFun '' ball 0 1})
    {G : Diagram (fun b : Option ι => b.elim roundUnknot L) T} (hG : E.IsDottedOn G)
    (hdot : (G.ball none).image ⊆ β.toFun '' ball 0 1) (d : ι → ℤ × ℤ)
    (v : ∀ i, A.space (L i) (d i)) :
    letI := optionOrder ι
    DirectSum.of (fun q => A.space T q)
        (G.surface.degree 2 fun b : Option ι => b.elim (0, ((2 : ℕ) : ℤ) - 1) d)
        (A.evaluate G (fun b : Option ι => b.elim (0, ((2 : ℕ) : ℤ) - 1) d) fun b =>
          match b with
          | none => x
          | some j => v j) =
      DirectSum.of (fun q => A.space T q) (E₁.surface.degree 2 d) (A.evaluate E₁ d v) := by
  have hbar : ∀ y ∈ barrel l, ‖s • y‖ < 1 := fun y hy => by
    have h := norm_sq_le_of_mem_hyperBarrel hl ((barrel_eq l).subset hy).1
    rw [norm_smul, Real.norm_of_nonneg hs.le]
    refine (pow_lt_one_iff_of_nonneg (mul_nonneg hs.le (norm_nonneg _)) two_ne_zero).1 ?_
    rw [mul_pow]
    exact (mul_le_mul_of_nonneg_left h (sq_nonneg s)).trans_lt hsmall
  have hbar' : (fun x => s • x) '' barrel l ⊆ closedBall (0 : Space) 1 := by
    rintro _ ⟨y, hy, rfl⟩
    exact mem_closedBall_zero_iff.2 (hbar y hy).le
  have hβi := injOn_closedBall_ball β
  let e : Unit ⊕ ι ≃ Option ι :=
    { toFun := fun i => match i with
        | .inl _ => none
        | .inr j => some j
      invFun := fun b => match b with
        | none => .inl ()
        | some j => .inr j
      left_inv := by rintro (_ | j) <;> rfl
      right_inv := by rintro (_ | j) <;> rfl }
  obtain ⟨H, hHb, hHS⟩ := G.exists_rename (L' := Sum.elim (fun _ : Unit => roundUnknot) L) e
    (by rintro (_ | j) <;> rfl)
  have hHl : H.ball (.inl ()) = G.ball none := hHb _
  have hHr : ∀ i, H.ball (.inr i) = G.ball (some i) := fun i => hHb _
  have hGE : ∀ i, EqOn (G.ball (some i)).toFun (E₁.ball i).toFun (closedBall 0 1) := fun i y hy =>
    (hG.ball_eq i hy).trans (hball i hy)
  have hsph : ∀ p, β.sphereMap p ∉ H.surface.carrier := fun p hp => by
    rw [hHS, hG.carrier] at hp
    obtain ⟨y, hy, he⟩ := hin.subset ⟨hp.1, mem_image_of_mem _ (sphere_subset_closedBall p.2)⟩
    have h1 := hβi (hbar' hy) (sphere_subset_closedBall p.2) he
    obtain ⟨z, hz, rfl⟩ := hy
    have h2 := hbar z hz
    rw [show s • z = (p : Space) from h1] at h2
    exact h2.ne (mem_sphere_zero_iff_norm.1 p.2)
  obtain ⟨D₁, D₃, hb₁, hc₁, hb₃, hc₃, hf₃, hn₃, hval⟩ := exists_split_off A H β hβ
    (fun _ => hHl ▸ hdot)
    (fun i => by
      rw [hHr, show (G.ball (some i)).image = (E₁.ball i).image from (hGE i).image_eq]
      exact hout i) hsph
  have hD₁ : (D₁.ball ()).toFun '' closedBall 0 1 ⊆ closedBall (0 : Space) 1 :=
    (D₁.image_subset' ()).trans ball_subset_closedBall
  have himage : ∀ t ⊆ closedBall (0 : Space) 1,
      β.toFun '' ((D₁.ball ()).toFun '' t) = (G.ball none).toFun '' t := fun t ht => by
    rw [image_image, ← hHl]
    exact image_congr fun q hq => (hb₁ () q (ht hq)).symm
  have hflat : flatDisc ⊆ closedBall (0 : Space) 1 := fun q hq => mem_closedBall_zero_iff.2 hq.1
  have hdot' : (G.ball none).toFun '' closedBall 0 1 ⊆ β.image :=
    hdot.trans (image_mono ball_subset_closedBall)
  have hinter : (D₁.ball ()).toFun '' closedBall 0 1 ∩ (fun x => s • x) '' barrel l =
      (D₁.ball ()).toFun '' flatDisc := by
    refine (hβi.image_eq_image_iff (inter_subset_left.trans hD₁)
      ((image_mono hflat).trans hD₁)).1 ?_
    rw [hβi.image_inter hD₁ hbar', himage _ subset_rfl, himage _ hflat, ← hin, ← hG.inter]
    exact subset_antisymm (fun y hy => ⟨hy.1, hy.2.1⟩) fun y hy => ⟨hy.1, hy.2, hdot' hy.1⟩
  have hc' : D₁.surface.carrier =
      (fun x => s • x) '' barrel l \ (D₁.ball ()).toFun '' ball 0 1 := by
    refine (hβi.image_eq_image_iff D₁.carrier_subset' (sdiff_subset.trans hbar')).1 ?_
    have h1 : (D₁.ball ()).toFun '' ball 0 1 ⊆ closedBall (0 : Space) 1 :=
      (image_mono ball_subset_closedBall).trans hD₁
    rw [hc₁, hHS, hG.carrier, (hβi.mono hbar').image_sdiff, hβi.image_inter hbar' h1,
      himage _ ball_subset_closedBall, ← hin, sdiff_self_inter, inter_sdiff_right_comm]
  let w : ∀ i, A.space (Sum.elim (fun _ : Unit => roundUnknot) L i)
      (Sum.elim (fun _ : Unit => ((0 : ℤ), ((2 : ℕ) : ℤ) - 1)) d i) := fun i => match i with
    | .inl _ => x
    | .inr j => v j
  have hv := hval (fun _ => (0, ((2 : ℕ) : ℤ) - 1)) d w 1
    ((evaluate_dotted_barrel hA hl hs hsmall hinter hc' hx).trans (one_smul _ _).symm)
  rw [one_smul] at hv
  let _ := optionOrder ι
  let _ := sumOrder Unit ι
  have hGH : DirectSum.of (fun q => A.space T q)
      (H.surface.degree 2 (Sum.elim (fun _ : Unit => ((0 : ℤ), ((2 : ℕ) : ℤ) - 1)) d))
      (A.evaluate H (Sum.elim (fun _ : Unit => ((0 : ℤ), ((2 : ℕ) : ℤ) - 1)) d) w) =
      DirectSum.of (fun q => A.space T q)
        (G.surface.degree 2 fun b : Option ι => b.elim (0, ((2 : ℕ) : ℤ) - 1) d)
        (A.evaluate G (fun b : Option ι => b.elim (0, ((2 : ℕ) : ℤ) - 1) d) fun b =>
          match b with
          | none => x
          | some j => v j) := by
    refine (A.of_evaluate_eq_of_renamed G H e.symm
      (fun i y _ => by rw [hHb, Equiv.apply_symm_apply]) ⟨by rw [hHS], by rw [hHS], by rw [hHS]⟩
      (by rintro (_ | j) <;> rfl)
      (d := fun b : Option ι => b.elim (0, ((2 : ℕ) : ℤ) - 1) d) (by rintro (_ | j) <;> rfl)
      (v := fun b => match b with
        | none => x
        | some j => v j) (v' := w) (by rintro (_ | j) <;> exact HEq.rfl)).trans ?_
    rw [koszulSign_of_strictMono, Units.val_one, one_smul]
    rintro (_ | i) (_ | j) h
    · exact absurd h (lt_irrefl _)
    · exact DotSlide.sumOrder_lt_iff.2 (Sum.Lex.sep _ _)
    · exact absurd (h.trans (DotSlide.optionOrder_none_lt i)) (lt_irrefl _)
    · exact DotSlide.sumOrder_lt_iff.2 (Sum.Lex.inr (DotSlide.optionOrder_some_lt_iff.1 h))
  have hdotβ : ∀ y, y ∉ β.toFun '' ball 0 1 → y ∉ (G.ball none).toFun '' ball 0 1 := fun y hy h =>
    hy (hdot (image_mono ball_subset_closedBall h))
  refine hGH.symm.trans (hv.trans ((A.of_evaluate_eq_of_renamed E₁ D₃ (Equiv.refl ι)
    (fun i y hy => by rw [Equiv.refl_apply, hb₃, hHr]; exact hGE i hy) ⟨?_, ?_, ?_⟩ (fun _ => rfl)
    (d := d) (fun _ => rfl) (v := v) fun _ => HEq.rfl).trans
      (by rw [koszulSign_refl, Units.val_one, one_smul])))
  · rw [hc₃, hHS, hG.carrier, hc]
    exact subset_antisymm (fun y hy => ⟨hy.1.1, hy.2⟩) fun y hy => ⟨⟨hy.1, hdotβ y hy.2⟩, hy.2⟩
  · rw [hf₃, hHS, hG.frames, hf]
    exact subset_antisymm (fun y hy => ⟨hy.1.1, hy.2⟩) fun y hy => ⟨⟨hy.1, hdotβ _ hy.2⟩, hy.2⟩
  · rw [hn₃, hHS, hG.normal, hn]
    exact subset_antisymm (fun y hy => ⟨hy.1.1, hy.2⟩) fun y hy => ⟨⟨hy.1, hdotβ _ hy.2⟩, hy.2⟩

end StatementNotions

end
