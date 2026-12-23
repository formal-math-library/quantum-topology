/-
Free stabilisations of link diagrams are free stabilisations of numbered diagrams.
-/
import Canon.Lemmas.Links5.Proofs.LinkDiagram.TwoDiscs
import Canon.Published5.LinkDiagram

/-!
# From free stabilisations of link diagrams to those of numbered diagrams

A free stabilisation of a link diagram (`Published5.LinkDiagram.IsFreeStabilisation`) adds two round
circles in one chart, with the new basepoint in the lens, the new point of the second kind in the
lower disc only and the old one in the upper disc only.  In the numbered diagrams
(`FloerAnalysis.Link.LinkPointed.IsFreeStep`) the circles are those of radius one about `± 1 / 2` in
a disc centred at the old point.  Here the first is shown to be the second, the basepoints being
numbered suitably.

## Main definitions

* `Links5.numbered Q σ τ`: the link diagram `Q` with its basepoints numbered by `σ` and `τ`.

## Main results

* `Links5.exists_isFreeStep`: a free stabilisation of link diagrams is a free step.
-/

open Set Metric Function Topology
open scoped Manifold ContDiff

noncomputable section

namespace Links5

open FloerAnalysis FloerAnalysis.BP Published5

variable {l : ℕ}

/-- A link diagram with its basepoints numbered in any way. -/
def numbered {k : ℕ} (Q : LinkDiagram l) (σ τ : Fin k ≃ Fin Q.k) :
    FloerAnalysis.Link.LinkPointed k where
  D := Q.toPointedDiagram
  w := Q.w ∘ σ
  z := Q.z ∘ τ
  w_injective := Q.w_injective.comp σ.injective
  range_w := σ.surjective.range_comp _

namespace LinkDiagram

variable (Q : LinkDiagram l)

/-- Every component of the complement of the lower circles holds the basepoints of one pair. -/
theorem z_mem_lower_iff {i j : Fin Q.k} :
    Q.z j ∈ connectedComponentIn (⋃ i, range (Q.lower i))ᶜ (Q.w i) ↔ j = i := by
  refine ⟨fun h => ?_, fun h => h ▸ Q.lower_pair j⟩
  have h1 := connectedComponentIn_eq h
  have h2 := connectedComponentIn_eq (Q.lower_pair j)
  have hm : ∀ m, Q.w m ∈ (⋃ i, range (Q.lower i))ᶜ := fun m h => Q.w_notMem m (Or.inl h)
  exact (Q.lower_component (Q.w i) (hm i)).unique
    (h1.trans h2.symm ▸ mem_connectedComponentIn (hm j)) (mem_connectedComponentIn (hm i))

/-- Every component of the complement of the upper circles holds one point of the second kind. -/
theorem existsUnique_z_mem_upper (i : Fin Q.k) :
    ∃! j, Q.z j ∈ connectedComponentIn (⋃ j, range (Q.upper j))ᶜ (Q.w i) := by
  obtain ⟨ν, hν, -⟩ := Q.upper_pair
  have hm : ∀ m, Q.w m ∈ (⋃ j, range (Q.upper j))ᶜ := fun m h => Q.w_notMem m (Or.inr h)
  refine ⟨ν i, hν i, fun j hj => ?_⟩
  obtain ⟨m, rfl⟩ := ν.surjective j
  have h1 := connectedComponentIn_eq hj
  have h2 := connectedComponentIn_eq (hν m)
  exact congrArg ν ((Q.upper_component (Q.w i) (hm i)).unique
    (h1.trans h2.symm ▸ mem_connectedComponentIn (hm m)) (mem_connectedComponentIn (hm i)))

/-- The basepoints of the second kind are distinct. -/
theorem z_injective : Injective Q.z := fun i _ h =>
  ((z_mem_lower_iff Q).1 (h ▸ Q.lower_pair i)).symm

/-- A connected set without lower circles holds at most the basepoints of one pair. -/
theorem eq_of_mem_lower {A : Set Q.Surface} (hA : IsPreconnected A)
    (hA' : Disjoint A (⋃ i, range (Q.lower i))) {n m : Fin Q.k} (hn : Q.w n ∈ A)
    (hm : Q.w m ∈ A ∨ Q.z m ∈ A) : m = n := by
  have hsub := hA.subset_connectedComponentIn hn fun _ h => disjoint_left.1 hA' h
  have hw : ∀ m, Q.w m ∈ (⋃ i, range (Q.lower i))ᶜ := fun m h => Q.w_notMem m (Or.inl h)
  rcases hm with hm | hm
  · exact (Q.lower_component (Q.w n) (hw n)).unique (hsub hm) (mem_connectedComponentIn (hw n))
  · exact (z_mem_lower_iff Q).1 (hsub hm)

/-- A connected set without upper circles which holds a basepoint of the first kind holds no other
and at most one of the second kind. -/
theorem eq_of_mem_upper {B : Set Q.Surface} (hB : IsPreconnected B)
    (hB' : Disjoint B (⋃ j, range (Q.upper j))) {n : Fin Q.k} (hn : Q.w n ∈ B) {m m' : Fin Q.k} :
    (Q.w m ∈ B → m = n) ∧ (Q.z m ∈ B → Q.z m' ∈ B → m = m') := by
  have hsub := hB.subset_connectedComponentIn hn fun _ h => disjoint_left.1 hB' h
  have hw : ∀ m, Q.w m ∈ (⋃ j, range (Q.upper j))ᶜ := fun m h => Q.w_notMem m (Or.inr h)
  exact ⟨fun hm => (Q.upper_component (Q.w n) (hw n)).unique (hsub hm)
    (mem_connectedComponentIn (hw n)), fun h h' =>
      (existsUnique_z_mem_upper Q n).unique (hsub h) (hsub h')⟩

end LinkDiagram

/-- What a free disc avoids is closed. -/
theorem isClosed_obstacles (D : PointedDiagram) {Z : Set D.Surface} (hZ : Z.Finite)
    (p : D.Surface) : IsClosed (obstacles D Z p) :=
  ((IsClosed.union (isClosed_iUnion_of_finite fun i =>
      (isCompact_range (D.lower_isSmoothEmbedding i).contMDiff.continuous).isClosed)
    (isClosed_iUnion_of_finite fun i =>
      (isCompact_range (D.upper_isSmoothEmbedding i).contMDiff.continuous).isClosed)).union
    (finite_range D.w).isClosed).union hZ.sdiff.isClosed

/-- A numbering of all elements but `n` is completed by `n`. -/
theorem exists_equiv_snoc {k k' : ℕ} {f : Fin k → Fin k'} {n : Fin k'} (hf : Injective f)
    (hn : ∀ j, f j ≠ n) (hs : ∀ m ≠ n, ∃ j, f j = m) :
    ∃ σ : Fin (k + 1) ≃ Fin k', ⇑σ = Fin.snoc f n := by
  refine ⟨Equiv.ofBijective (Fin.snoc f n) ⟨Fin.snoc_injective_iff.2 ⟨hf, fun ⟨j, hj⟩ => hn j hj⟩,
    fun m => ?_⟩, rfl⟩
  by_cases hm : m = n
  · exact ⟨Fin.last k, by simp [hm]⟩
  · obtain ⟨j, hj⟩ := hs m hm
    exact ⟨j.castSucc, by simp [hj]⟩

/-- The images of the circles of a family which consists of those of another and one more. -/
theorem range_comp_eq_insert {X Y : Type*} (e : X → Y) {m m' : ℕ} {f : Fin m → Circle → X}
    {f' : Fin m' → Circle → X} {C : Set X}
    (h : range (range ∘ f) = insert C (range (range ∘ f'))) :
    range (fun j => range (e ∘ f j)) = insert (e '' C) (range fun j => range (e ∘ f' j)) := by
  simp only [range_comp e]
  rw [show (fun j => e '' range (f j)) = (e '' ·) ∘ (range ∘ f) from rfl, range_comp, h,
    image_insert_eq, ← range_comp]
  rfl

/-- An open disc whose boundary is one circle of a family and whose closure misses the others
contains no point of the circles. -/
theorem disjoint_disc {X Y : Type*} [TopologicalSpace Y] (c : OpenPartialHomeomorph Y ℂ) {e : X → Y}
    {m m' : ℕ} {γ : Fin m → Circle → X} {γ' : Fin m' → Circle → Y} {p : ℂ} {ρ : ℝ}
    (hsub : closedBall p ρ ⊆ c.target)
    (h : range (range ∘ γ') = insert (c.symm '' sphere p ρ) (range fun i => range (e ∘ γ i)))
    (hdis : Disjoint (c.symm '' closedBall p ρ) (e '' ⋃ i, range (γ i))) :
    Disjoint (c.symm '' ball p ρ) (⋃ i, range (γ' i)) := by
  refine disjoint_iUnion_right.2 fun j => ?_
  have hj : range (γ' j) ∈ range (range ∘ γ') := ⟨j, rfl⟩
  rw [h] at hj
  rcases hj with hj | ⟨j', hj⟩
  · rw [hj]
    exact sphere_disjoint_ball.symm.image c.symm.injOn (ball_subset_closedBall.trans hsub)
      (sphere_subset_closedBall.trans hsub)
  · rw [← hj]
    exact hdis.mono (image_mono ball_subset_closedBall) ((range_comp e (γ j')).subset.trans
      (image_mono fun _ h => mem_iUnion.2 ⟨j', h⟩))

/-- **To numbered diagrams.**  A free stabilisation of link diagrams is a free step between suitable
numberings. -/
theorem exists_isFreeStep {P Q : LinkDiagram l} {i : Fin P.k} (h : P.IsFreeStabilisation Q i) :
    ∃ σ τ : Fin (P.k + 1) ≃ Fin Q.k,
      Q.component ∘ σ = Fin.snoc P.component (P.component i) ∧
      Q.component ∘ τ = Fin.snoc P.component (P.component i) ∧
      (numbered P (Equiv.refl _) (Equiv.refl _)).IsFreeStep i (numbered Q σ τ) := by
  obtain ⟨e, n, c, a, b, r, s, heo, hcar, hcomp, hc, hsub, h2, hdis, hlow, hup, hwn, hzn, hzi⟩ := h
  -- the discs avoid the circles
  have hsub' : ball a r ⊆ c.target ∧ sphere a r ⊆ c.target ∧ ball b s ⊆ c.target ∧
      sphere b s ⊆ c.target :=
    ⟨fun _ h => hsub (Or.inl (ball_subset_closedBall h)),
      fun _ h => hsub (Or.inl (sphere_subset_closedBall h)),
      fun _ h => hsub (Or.inr (ball_subset_closedBall h)),
      fun _ h => hsub (Or.inr (sphere_subset_closedBall h))⟩
  have hA : Disjoint (c.symm '' ball a r) (⋃ i, range (Q.lower i)) :=
    disjoint_disc c (fun _ h => hsub (Or.inl h)) hlow
      (hdis.mono (image_mono subset_union_left) (image_mono subset_union_left))
  have hB : Disjoint (c.symm '' ball b s) (⋃ i, range (Q.upper i)) :=
    disjoint_disc c (fun _ h => hsub (Or.inr h)) hup
      (hdis.mono (image_mono subset_union_right) (image_mono subset_union_right))
  have hAc : IsPreconnected (c.symm '' ball a r) :=
    (convex_ball a r).isPreconnected.image _ (c.continuousOn_symm.mono hsub'.1)
  have hBc : IsPreconnected (c.symm '' ball b s) :=
    (convex_ball b s).isPreconnected.image _ (c.continuousOn_symm.mono hsub'.2.2.1)
  -- the images of the basepoints
  have hwi : ∀ j, ∃ m, Q.component m = P.component j ∧ m ≠ n ∧ e (P.w j) = Q.w m := fun j => by
    obtain ⟨m, ⟨h1, h2⟩, h3⟩ := (hcar (P.component j)).1.subset
      (mem_image_of_mem e (mem_image_of_mem P.w (show P.component j = P.component j from rfl)))
    exact ⟨m, h1, h2, h3.symm⟩
  have hzi' : ∀ j, ∃ m, Q.component m = P.component j ∧ m ≠ n ∧ e (P.z j) = Q.z m := fun j => by
    obtain ⟨m, ⟨h1, h2⟩, h3⟩ := (hcar (P.component j)).2.subset
      (mem_image_of_mem e (mem_image_of_mem P.z (show P.component j = P.component j from rfl)))
    exact ⟨m, h1, h2, h3.symm⟩
  choose σ hσc hσn hσ using hwi
  choose τ hτc hτn hτ using hzi'
  have hcl : ∀ x, x ∉ (⋃ i, range (Q.lower i)) ∪ (⋃ i, range (Q.upper i)) →
      x ∈ c.symm '' (closedBall a r ∪ closedBall b s) →
      x ∈ c.symm '' ball a r ∨ x ∈ c.symm '' ball b s := by
    rintro x hx ⟨ζ, hζ | hζ, rfl⟩
    · rcases eq_or_lt_of_le (mem_closedBall.1 hζ) with h | h
      · refine absurd (Or.inl ?_) hx
        have : c.symm '' sphere a r ∈ range (range ∘ Q.lower) := hlow ▸ mem_insert _ _
        obtain ⟨j, hj⟩ := this
        exact mem_iUnion.2 ⟨j, hj.symm.subset (mem_image_of_mem _ h)⟩
      · exact Or.inl (mem_image_of_mem _ h)
    · rcases eq_or_lt_of_le (mem_closedBall.1 hζ) with h | h
      · refine absurd (Or.inr ?_) hx
        have : c.symm '' sphere b s ∈ range (range ∘ Q.upper) := hup ▸ mem_insert _ _
        obtain ⟨j, hj⟩ := this
        exact mem_iUnion.2 ⟨j, hj.symm.subset (mem_image_of_mem _ h)⟩
      · exact Or.inr (mem_image_of_mem _ h)
  have hwA : Q.w n ∈ c.symm '' ball a r := image_mono inter_subset_left hwn
  have hwB : Q.w n ∈ c.symm '' ball b s := image_mono inter_subset_right hwn
  have hKW : c.symm '' (closedBall a r ∪ closedBall b s) ⊆
      (e '' obstacles P.toPointedDiagram (range P.z) (P.z i))ᶜ := by
    rintro x hx ⟨o, ho, rfl⟩
    rcases ho with (ho | ⟨j, rfl⟩) | ⟨⟨j, rfl⟩, hj⟩
    · exact disjoint_left.1 hdis hx (mem_image_of_mem e ho)
    · rw [hσ] at hx
      rcases hcl _ (Q.w_notMem _) hx with h | h
      · exact hσn j (LinkDiagram.eq_of_mem_lower Q hAc hA hwA (Or.inl h))
      · exact hσn j ((LinkDiagram.eq_of_mem_upper Q hBc hB hwB (m' := n)).1 h)
    · rw [hτ] at hx
      rcases hcl _ (Q.z_notMem _) hx with h | h
      · exact hτn j (LinkDiagram.eq_of_mem_lower Q hAc hA hwA (Or.inr h))
      · exact hj (e.injective ((hτ j).trans ((congrArg Q.z
          ((LinkDiagram.eq_of_mem_upper Q hBc hB hwB).2 h
            (hτ i ▸ image_mono sdiff_subset hzi))).trans (hτ i).symm)))
  -- the picture
  obtain ⟨φ₀, O, hφ₀, hO, hφW, hpic₀⟩ := exists_isDisc_carriesPicture hc hsub h2
    (e.toHomeomorph.isClosedMap _ (isClosed_obstacles P.toPointedDiagram (finite_range P.z)
      (P.z i))).isOpen_compl hKW
  have hbO : ball (-(1 / 2) : ℂ) 1 ⊆ O ∧ closedBall (-(1 / 2) : ℂ) 1 ⊆ O ∧
      ball (1 / 2 : ℂ) 1 ⊆ O ∧ closedBall (1 / 2 : ℂ) 1 ⊆ O :=
    ⟨fun _ h => hO (twoDiscs_subset (Or.inl (ball_subset_closedBall h))),
      fun _ h => hO (twoDiscs_subset (Or.inl h)),
      fun _ h => hO (twoDiscs_subset (Or.inr (ball_subset_closedBall h))),
      fun _ h => hO (twoDiscs_subset (Or.inr h))⟩
  have hdiff : ∀ {T T' : Set ℂ} {x : Q.Surface}, T ⊆ c.target → T' ⊆ c.target →
      x ∈ c.symm '' (T \ T') → x ∈ c.symm '' T \ c.symm '' T' := by
    rintro T T' x hT hT' ⟨ζ, hζ, rfl⟩
    exact ⟨mem_image_of_mem _ hζ.1, fun ⟨ζ', hζ', h⟩ =>
      hζ.2 (c.symm.injOn (hT' hζ') (hT hζ.1) h ▸ hζ')⟩
  have hdiff' : ∀ {T T' : Set ℂ} {x : Q.Surface}, x ∈ φ₀ '' T \ φ₀ '' T' → x ∈ φ₀ '' (T \ T') := by
    rintro T T' x ⟨⟨ζ, hζ, rfl⟩, h⟩
    exact ⟨ζ, ⟨hζ, fun h' => h (mem_image_of_mem _ h')⟩, rfl⟩
  obtain ⟨φ, hφ, hφ2, hpic, hφ0, hφm, hφp⟩ := exists_isDisc_marked hφ₀ hO hpic₀ (x := Q.w n)
    (y := Q.z n) (z := e (P.z i)) (by
      rw [lens, hφ₀.injOn.image_inter hbO.1 hbO.2.2.1, hpic₀.1, hpic₀.2.2.1]
      exact ⟨hwA, hwB⟩) (by
      refine hdiff' ?_
      rw [hpic₀.1, hpic₀.2.2.2]
      exact hdiff hsub'.1 (fun _ h => hsub (Or.inr h)) hzn) (by
      refine hdiff' ?_
      rw [hpic₀.2.2.1, hpic₀.2.1]
      exact hdiff hsub'.2.2.1 (fun _ h => hsub (Or.inl h)) hzi)
  have hei : ∀ x, 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e x : ℂ →L[ℝ] ℂ).det := fun x => heo x (mem_univ x)
  -- the disc in the first diagram
  set ψ₁ : ℂ → P.Surface := e.symm ∘ φ
  have hψ₁ : IsDisc ψ₁ O := ⟨hφ.isOpen, e.symm.contMDiff.comp_contMDiffOn hφ.contMDiffOn,
    fun a ha b hb h => hφ.injOn ha hb (e.symm.injective h), fun z hz =>
      det_mfderiv_comp_pos (hφ.mdifferentiableAt hz) (e.symm.contMDiff.mdifferentiable (by simp) _)
        (hφ.det_pos z hz) (det_mfderiv_symm_pos e hei _)⟩
  have hU : ball (0 : ℂ) 2 ⊆ O := ball_subset_closedBall.trans hO
  obtain ⟨g, hg, hgfix, hg0⟩ := exists_diffeomorph_push (hψ₁.isOpen_image isOpen_ball hU)
    ((convex_ball (0 : ℂ) 2).isPreconnected.image ψ₁ (hψ₁.contMDiffOn.continuousOn.mono hU))
    (mem_image_of_mem ψ₁ (mem_ball_self two_pos))
    (mem_image_of_mem ψ₁ (show (1 : ℂ) ∈ ball (0 : ℂ) 2 by simp))
  set ψ : ℂ → P.Surface := g ∘ ψ₁
  have hψ₁2 : Disjoint (ψ₁ '' closedBall 0 2)
      (obstacles P.toPointedDiagram (range P.z) (P.z i)) := by
    refine disjoint_left.2 ?_
    rintro _ ⟨ζ, hζ, rfl⟩ h
    refine hφW (hφ2 ▸ mem_image_of_mem φ hζ) ⟨_, h, ?_⟩
    exact e.apply_symm_apply _
  have hgo : ∀ x ∈ obstacles P.toPointedDiagram (range P.z) (P.z i), g x = x := fun x hx =>
    hgfix x fun h => disjoint_left.1 hψ₁2 (image_mono ball_subset_closedBall h) hx
  have hfree : IsFreeDisc P.toPointedDiagram (range P.z) (P.z i) ψ O := by
    refine ⟨finite_range _, ⟨hφ.isOpen, g.contMDiff.comp_contMDiffOn hψ₁.contMDiffOn,
      fun a ha b hb h => hψ₁.injOn ha hb (g.injective h), fun z hz =>
        det_mfderiv_comp_pos (hψ₁.mdifferentiableAt hz) (g.contMDiff.mdifferentiable (by simp) _)
          (hψ₁.det_pos z hz) (hg _)⟩, hO, hg0.trans ?_, ?_⟩
    · show e.symm (φ 1) = P.z i
      rw [hφp]
      exact e.symm_apply_apply _
    · rw [show ψ '' closedBall 0 2 = ψ₁ '' closedBall 0 2 from (image_comp _ _ _).trans
        (image_eq_of_forall_notMem g.toEquiv hgfix (Or.inl (image_mono ball_subset_closedBall)))]
      exact hψ₁2
  let e' : P.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ Q.Surface := g.symm.trans e
  have he'ψ : ∀ ζ, e' (ψ ζ) = φ ζ := fun ζ => by
    show e (g.symm (g (e.symm (φ ζ)))) = φ ζ
    exact (congrArg e (g.symm_apply_apply _)).trans (e.apply_symm_apply _)
  have he'o : ∀ x ∈ obstacles P.toPointedDiagram (range P.z) (P.z i), e' x = e x := fun x hx => by
    show e (g.symm x) = e x
    exact congrArg e ((congrArg g.symm (hgo x hx)).symm.trans (g.symm_apply_apply x))
  obtain ⟨σ', hσ'⟩ := exists_equiv_snoc (f := σ) (n := n)
    (fun j j' h => P.w_injective (e.injective ((hσ j).trans ((congrArg Q.w h).trans (hσ j').symm))))
    hσn fun m hm => by
      obtain ⟨_, ⟨j, -, rfl⟩, h⟩ := (hcar (Q.component m)).1.superset
        (mem_image_of_mem Q.w ⟨rfl, hm⟩)
      exact ⟨j, Q.w_injective ((hσ j).symm.trans h)⟩
  obtain ⟨τ', hτ'⟩ := exists_equiv_snoc (f := τ) (n := n)
    (fun j j' h => LinkDiagram.z_injective P
      (e.injective ((hτ j).trans ((congrArg Q.z h).trans (hτ j').symm))))
    hτn fun m hm => by
      obtain ⟨_, ⟨j, -, rfl⟩, h⟩ := (hcar (Q.component m)).2.superset
        (mem_image_of_mem Q.z ⟨rfl, hm⟩)
      exact ⟨j, LinkDiagram.z_injective Q ((hτ j).symm.trans h)⟩
  refine ⟨σ', τ', ?_, ?_, ?_⟩
  · rw [hσ', Fin.comp_snoc, hcomp, show Q.component ∘ σ = P.component from funext hσc]
  · rw [hτ', Fin.comp_snoc, hcomp, show Q.component ∘ τ = P.component from funext hτc]
  have hlo : ∀ j, range (e' ∘ P.lower j) = range (e ∘ P.lower j) := fun j =>
    congrArg range (funext fun u => he'o _ (Or.inl (Or.inl (Or.inl (mem_iUnion.2 ⟨j, u, rfl⟩)))))
  have hup' : ∀ j, range (e' ∘ P.upper j) = range (e ∘ P.upper j) := fun j =>
    congrArg range (funext fun u => he'o _ (Or.inl (Or.inl (Or.inr (mem_iUnion.2 ⟨j, u, rfl⟩)))))
  have hwo : ∀ j, e' (P.w j) = Q.w (σ j) := fun j =>
    (he'o _ (Or.inl (Or.inr ⟨j, rfl⟩))).trans (hσ j)
  have hcircle : ∀ (t p : ℂ) (ρ : ℝ), closedBall t 1 ⊆ O → closedBall p ρ ⊆ c.target →
      φ '' ball t 1 = c.symm '' ball p ρ → φ '' closedBall t 1 = c.symm '' closedBall p ρ →
      e' '' range (discCircle ψ t) = c.symm '' sphere p ρ := by
    intro t p ρ h1 h2 h3 h4
    rw [range_discCircle, ← closedBall_sdiff_ball, ← closedBall_sdiff_ball,
      (c.symm.injOn.mono h2).image_sdiff_subset ball_subset_closedBall, ← h3, ← h4,
      ← (hφ.injOn.mono h1).image_sdiff_subset ball_subset_closedBall, ← image_comp]
    exact image_congr fun ζ _ => he'ψ ζ
  refine ⟨ψ, O, hfree, e', ⟨fun x _ => ?_, ?_, ?_, ?_⟩, fun j => ?_, ?_, fun j hj => ?_, ?_, ?_⟩
  · exact det_mfderiv_comp_pos (f := g.symm) (g := e) (g.symm.contMDiff.mdifferentiable (by simp) x)
      (e.contMDiff.mdifferentiable (by simp) _) (det_mfderiv_symm_pos g hg x) (hei _)
  · refine (range_comp_eq_insert e' hfree.range_lower).trans ?_
    rw [hcircle _ a r hbO.2.1 (fun _ h => hsub (Or.inl h)) hpic.1 hpic.2.1]
    exact (congrArg (insert _) (congrArg range (funext hlo))).trans hlow.symm
  · refine (range_comp_eq_insert e' hfree.range_upper).trans ?_
    rw [hcircle _ b s hbO.2.2.2 (fun _ h => hsub (Or.inr h)) hpic.2.2.1 hpic.2.2.2]
    exact (congrArg (insert _) (congrArg range (funext hup'))).trans hup.symm
  · refine (congrArg (e' '' ·) hfree.range_w).trans ?_
    show e' '' insert (ψ 0) (range P.w) = range Q.w
    rw [image_insert_eq, he'ψ, hφ0, ← range_comp, show e' ∘ P.w = Q.w ∘ σ from funext hwo,
      ← σ'.surjective.range_comp Q.w, hσ', Fin.comp_snoc, Fin.range_snoc]
  · show e' (P.w j) = Q.w (σ' j.castSucc)
    rw [hσ', Fin.snoc_castSucc]
    exact hwo j
  · show e' (ψ 0) = Q.w (σ' (Fin.last _))
    rw [hσ', Fin.snoc_last, he'ψ, hφ0]
  · show e' (P.z j) = Q.z (τ' j.castSucc)
    rw [hτ', Fin.snoc_castSucc, ← hτ]
    exact he'o _ (Or.inr ⟨⟨j, rfl⟩, fun h => hj (LinkDiagram.z_injective P h)⟩)
  · show e' (ψ 1) = Q.z (τ' i.castSucc)
    rw [hτ', Fin.snoc_castSucc, he'ψ, hφp, hτ]
  · show e' (ψ (-1)) = Q.z (τ' (Fin.last _))
    rw [hτ', Fin.snoc_last, he'ψ, hφm]

end Links5
