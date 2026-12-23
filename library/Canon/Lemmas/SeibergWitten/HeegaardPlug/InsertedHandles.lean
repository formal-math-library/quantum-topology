/-
Handles which are put into a field of the plug.
-/
import Canon.Lemmas.Manifold.CechDeRham.WedgeDifferential
import Canon.Lemmas.SeibergWitten.HeegaardPlug.BallFrames
import Canon.Lemmas.SeibergWitten.HeegaardPlug.HandlePlace
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LineDomain
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LineStripFrame
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LineStripLengths
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PathOfLengths
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ScaledNeck

/-!
# Handles in the place of zeros

If there are places for handles at all zeros of a field of the plug, the handles can be put there.
The lengths are given near the places and far from them, so the frame of the field is joined to one
with these lengths, and this one is turned into the frames of the handles. If the latter are
multiples of the frame near the zeros, so are all frames of the path.

## Main results

* `SeibergWitten.HeegaardPlug.PlugField.IsHandlePlace.exists_isLineFrame`: the lengths behind the
  pages.
* `SeibergWitten.HeegaardPlug.PlugField.exists_alignedField`: the field with the handles.
-/

open Complex Manifold Matrix Metric Set Topology
open scoped ContDiff Manifold Matrix

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- A two-form on multiples of two vectors. -/
theorem twoForm_smul_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (η : E [⋀^Fin 2]→L[ℝ] ℝ) (r : ℝ) (u v : E) : η ![r • u, r • v] = r ^ 2 * η ![u, v] := by
  obtain ⟨B, hB⟩ := EmbeddedContact.exists_pairing (E := E)
  rw [← hB, ← hB, map_smul, map_smul, _root_.smul_apply, smul_eq_mul, smul_eq_mul]
  ring

/-- A smaller open set of coordinates. -/
theorem IsSmoothChart.restr {E H E' H' X Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace X] [ChartedSpace H X]
    [TopologicalSpace Y] [ChartedSpace H' Y] {f : OpenPartialHomeomorph X Y}
    (h : IsSmoothChart I I' f) (s : Set X) : IsSmoothChart I I' (f.restr s) :=
  ⟨h.contMDiffOn.mono inter_subset_left, h.contMDiffOn_symm.mono inter_subset_left⟩

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ}

/-- In the metrics of frames with the same lengths the field of a two-form has one length. -/
theorem HasSameLengths.sum_extDeriv_sq {e f : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (hf : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ f univ) {x : M}
    (h : HasSameLengths e f x) (α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ) :
    ∑ k, extDeriv (𝓡 3) α x ![e (k + 1) x, e (k + 2) x] ^ 2 =
      ∑ k, extDeriv (𝓡 3) α x ![f (k + 1) x, f (k + 2) x] ^ 2 := by
  rw [HeegaardPlug.sum_extDeriv_sq he α e, HeegaardPlug.sum_extDeriv_sq he α f,
    (hasSameLengths_iff he (isUnit_det_frameMatrix he he x).ne_zero
      (isUnit_det_frameMatrix he hf x).ne_zero).1 h]

/-- Multiples of the frame of a field, carried by a chart. -/
theorem IsSmoothChart.isLocalFrameOn_smul_pushedFrame
    {φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) M} (hφ : IsSmoothChart (𝓡 3) (𝓡 3) φ)
    (H : ExactField (Manifold.Orientation.euclidean 3)) {r : ℝ} (hr : r ≠ 0) :
    IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞
      (fun k x => r • pushedFrame (𝓡 3) (𝓡 3) φ H.frame k x) φ.target := by
  have h1 := isLocalFrameOn_sum_smul H.isFrame (P := fun _ => r • 1) (fun i j => contMDiff_const)
    fun _ => (isUnit_iff_ne_zero.2 (by simp [hr]))
  have h2 := hφ.isLocalFrameOn_pushedFrame (h1.mono (subset_univ φ.source)) subset_rfl
  rw [φ.image_source_eq_target] at h2
  refine h2.congr fun k x _ => ?_
  have h3 : ∑ j, (r • (1 : Matrix (Fin 3) (Fin 3) ℝ)) k j • H.frame j (φ.symm x) =
    r • H.frame k (φ.symm x) := by simp [Matrix.one_apply]
  exact (congrArg (mfderiv (𝓡 3) (𝓡 3) φ (φ.symm x)) h3).trans (map_smul _ _ _)

variable {thin : Set (S × ℝ)} {T L w d : ℝ} {F : PlugField o ι a b c thin T L} {A₀ A : Set M}
  {H : Handle w d} {σ ε δ μ B b' D : ℝ} {P : ℂ → S} {ν : ℂ × ℝ → ℂ}
  {φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) M} {n : ℂ × ℝ → M}

/-- The frames along the lines behind the pages. -/
theorem PlugField.IsHandlePlace.exists_isLineFrame
    (h : F.IsHandlePlace A₀ A H σ P ν ε δ μ B b' D φ n) (hσ : σ = 1 ∨ σ = -1) (hd : 0 < d)
    (hδ : 0 < δ) (hμ : 0 < μ) (hν : IsSqueeze w (2 * δ) P ν) :
    let s := wideDomain (2 * δ) μ (D - μ * b') (-2 * δ) (D - μ * (d + 1))
    IsOpen (n '' s) ∧ ∃ ℓ : Fin 3 → (x : M) → TangentSpace (𝓡 3) x,
      IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ ℓ (n '' s) ∧
        ∀ p ∈ s, IsLineFrame (-σ) (ν (p.1, p.2 / μ)) n ℓ p ∧
          0 < (frameMatrix F.isFrame ℓ (n p)).det ∧
            ∑ k, extDeriv (𝓡 3) F.form (n p) ![ℓ (k + 1) (n p), ℓ (k + 2) (n p)] ^ 2 = 1 := by
  intro s
  have hs (p : ℂ × ℝ) (hp : p ∈ s) : |p.1.im| < 2 * δ :=
    abs_im_lt_of_mem_wideDomain (by positivity) hμ hp
  have hD : D - μ * (d + 1) ≤ D := by
    have h1 : 0 ≤ μ * (d + 1) := by positivity
    linarith
  refine (h.isLineStrip.mono (isOpen_wideDomain _ _ _ _ _)
    (wideDomain_subset le_rfl le_rfl le_rfl hD)).exists_isLineFrame (ν := fun p => ν (p.1, p.2 / μ))
    (by rcases hσ with rfl | rfl <;> simp)
    (hν.contDiffOn.comp (by fun_prop) fun p hp => ⟨hs p hp, mem_univ _⟩)
    (fun p hp => hν.im_pos _ _ (hs p hp)) fun p _ k => ?_
  have h1 : Function.Periodic (fun z => ν (z, p.2 / μ)) (w : ℂ) := fun z => hν.add_period z _
  exact h1.int_mul k p.1

variable (F) in
/-- **Handles put into a field**: places for handles at all zeros give an aligned field. -/
theorem PlugField.exists_alignedField [T2Space M] [CompactSpace M]
    (hA₀ : IsClosed A₀) (hA : A₀ ⊆ interior A) (hF : F.handles ⊆ A₀) (hd : 0 < d)
    (H : Handle w d) {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B b' : ℝ}
    (hδ : 0 < δ) (hμ : 0 < μ) (hB : H.core < B) (hν : ∀ j, IsSqueeze w (2 * δ) (P j) (ν j))
    {D : Fin g ⊕ Fin g → ℝ}
    {φ : Fin g ⊕ Fin g → OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) M}
    {n : Fin g ⊕ Fin g → ℂ × ℝ → M}
    (h : ∀ j, F.IsHandlePlace A₀ A H (zeroSign j) (P j) (ν j) ε δ μ B b' (D j) (φ j) (n j))
    (h0 : ∀ j, φ j 0 = Sum.elim (fun i => F.lower i 0) (fun i => F.upper i 0) j)
    (hv : ∀ j, ∀ p ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) (B + 1), ∃ c > 0,
      F.vector (F.field (φ j p)) (φ j p) =
        (zeroSign j * c) • mfderiv (𝓡 3) (𝓡 3) (φ j) p !₂[p 0, p 1, -2 * p 2])
    (hφF : ∀ j, ∃ r : ℝ, 0 < r ∧ ∀ᶠ p in 𝓝 (0 : EuclideanSpace ℝ (Fin 3)), ∀ k,
      mfderiv (𝓡 3) (𝓡 3) (φ j) p (H.frame k p) = r • F.frame k (φ j p))
    (hφn : Pairwise fun i j => Disjoint
      ((φ i).target ∪ n i '' wideDomain (2 * δ) μ (D i - μ * b') (-2 * δ) (D i))
      ((φ j).target ∪ n j '' wideDomain (2 * δ) μ (D j - μ * b') (-2 * δ) (D j)))
    {γ : Fin g ⊕ Fin g → (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
    (hγ : ∀ j, IsSmoothForm (𝓡 3) (γ j))
    (hγ0 : ∀ j, ∀ x ∉ φ j '' closedBall 0 H.core, γ j x = 0)
    (hγμ : ∀ j x, ∀ u : Fin 3 → ℝ, u ⬝ᵥ u ≤ 1 → |γ j x fun _ => F.vector u x| ≤ μ)
    (hγd : ∀ j, ∀ p ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) (B + 1),
      ∀ v v' : EuclideanSpace ℝ (Fin 3), extDeriv (𝓡 3) (F.form + γ j) (φ j p)
        ![mfderiv (𝓡 3) (𝓡 3) (φ j) p v, mfderiv (𝓡 3) (𝓡 3) (φ j) p v'] =
          zeroSign j * μ ^ 2 * extDeriv (𝓡 3) H.form p ![v, v']) :
    ∃ N : AlignedField F A H P ν ε δ μ B, N.reach = b' + 1 ∧ (∀ j p, N.handle j p = φ j p) ∧
      N.line = n ∧ N.delay = D ∧ JoinedFrames (range fun j => φ j 0) F.frame N.frame := by
  classical
  have hσ (j : Fin g ⊕ Fin g) : zeroSign j = 1 ∨ zeroSign j = -1 := by
    rcases j with i | i
    exacts [Or.inl rfl, Or.inr rfl]
  have hσ' (j : Fin g ⊕ Fin g) : -zeroSign j = 1 ∨ -zeroSign j = -1 :=
    (hσ j).symm.imp (fun h => by rw [h, neg_neg]) fun h => by rw [h]
  let W (j : Fin g ⊕ Fin g) : Set (ℂ × ℝ) :=
    wideDomain (2 * δ) μ (D j - μ * b') (-2 * δ) (D j - μ * (d + 1))
  have hW (j : Fin g ⊕ Fin g) (p : ℂ × ℝ) (hp : p ∈ W j) : 0 < (ν j (p.1, p.2 / μ)).im :=
    (hν j).im_pos _ _ (abs_im_lt_of_mem_wideDomain (by positivity) hμ hp)
  let W' (j : Fin g ⊕ Fin g) : Set (ℂ × ℝ) :=
    wideDomain (2 * δ) μ (D j - μ * b') (-2 * δ) (D j)
  have hWW' (j : Fin g ⊕ Fin g) : W j ⊆ W' j := wideDomain_subset le_rfl le_rfl le_rfl (by
    have h1 : 0 ≤ μ * (d + 1) := by positivity
    linarith)
  have hij {i j : Fin g ⊕ Fin g} {x : M} (hi : x ∈ (φ i).target ∪ n i '' W i)
      (hj : x ∈ (φ j).target ∪ n j '' W j) : i = j :=
    by_contra fun hne => disjoint_left.1 (hφn hne)
      (hi.imp_right fun h => image_mono (hWW' i) h) (hj.imp_right fun h => image_mono (hWW' j) h)
  have hs (j : Fin g ⊕ Fin g) {r : ℝ} (hr : r < B + 1) : closedBall 0 r ⊆ (φ j).source :=
    (h j).source_eq ▸ closedBall_subset_ball hr
  have ht (j : Fin g ⊕ Fin g) {r : ℝ} (hr : r < B + 1) : φ j '' closedBall 0 r ⊆ (φ j).target :=
    image_subset_iff.2 fun p hp => (φ j).map_source (hs j hr hp)
  have hc (j : Fin g ⊕ Fin g) {r : ℝ} (hr : r < B + 1) : IsClosed (φ j '' closedBall 0 r) :=
    ((isCompact_closedBall _ _).image_of_continuousOn
      ((φ j).continuousOn.mono (hs j hr))).isClosed
  have hBc : H.core < B + 1 := by linarith
  -- the one-form
  let β := F.form + ∑ j, γ j
  have hβ : IsSmoothForm (𝓡 3) β :=
    F.isSmoothForm.add (CechDeRham.isSmoothForm_sum _ fun j _ => hγ j)
  let V : Set M := ⋃ j, φ j '' closedBall 0 H.core
  have hV : IsClosed V := isClosed_iUnion_of_finite fun j => hc j hBc
  have hVx {x : M} (hx : x ∉ V) (j : Fin g ⊕ Fin g) : x ∉ φ j '' closedBall 0 H.core :=
    fun h => hx (mem_iUnion.2 ⟨j, h⟩)
  have hβV (x : M) (hx : x ∉ V) : β x = F.form x := by
    have h1 : (∑ j, γ j) x = 0 := by
      rw [Finset.sum_apply]
      exact Finset.sum_eq_zero fun j _ => hγ0 j x (hVx hx j)
    exact (congrArg (F.form x + ·) h1).trans (add_zero _)
  have hβφ (j : Fin g ⊕ Fin g) (x : M) (hx : x ∈ (φ j).target) : β x = (F.form + γ j) x := by
    have h1 : (∑ j, γ j) x = γ j x := by
      rw [Finset.sum_apply]
      exact Finset.sum_eq_single j (fun i _ hi => hγ0 i x fun h1 =>
        hi (hij (Or.inl (ht i hBc h1)) (Or.inl hx))) (by simp)
    exact congrArg (F.form x + ·) h1
  have hdV (x : M) (hx : x ∉ V) : extDeriv (𝓡 3) β x = extDeriv (𝓡 3) F.form x :=
    extDeriv_congr_of_eqOn hV.isOpen_compl hβV hx
  have hdφ (j : Fin g ⊕ Fin g) (x : M) (hx : x ∈ (φ j).target) :
      extDeriv (𝓡 3) β x = extDeriv (𝓡 3) (F.form + γ j) x :=
    extDeriv_congr_of_eqOn (φ j).open_target (hβφ j) hx
  -- the frames on the balls
  let f (j : Fin g ⊕ Fin g) (k : Fin 3) (x : M) : TangentSpace (𝓡 3) x :=
    μ⁻¹ • pushedFrame (𝓡 3) (𝓡 3) (φ j) H.frame k x
  have hf (j : Fin g ⊕ Fin g) :=
    (h j).isSmoothChart.isLocalFrameOn_smul_pushedFrame H.toExactField (inv_ne_zero hμ.ne')
  have hfp (j : Fin g ⊕ Fin g) (x : M) (hx : x ∈ (φ j).target) :
      0 < (frameMatrix F.isFrame (f j) x).det := by
    have h1 : frameMatrix F.isFrame (f j) x =
        μ⁻¹ • frameMatrix F.isFrame (pushedFrame (𝓡 3) (𝓡 3) (φ j) H.frame) x := by
      ext k l
      exact map_smul (F.isFrame.coeff l x) _ _
    rw [h1, det_smul]
    exact mul_pos (by positivity) ((h j).det_pos x hx)
  have hfβ (j : Fin g ⊕ Fin g) (p : EuclideanSpace ℝ (Fin 3)) (hp : p ∈ (φ j).source)
      (k : Fin 3) : extDeriv (𝓡 3) β (φ j p) ![f j (k + 1) (φ j p), f j (k + 2) (φ j p)] =
        zeroSign j * H.field p k := by
    have h1 (l : Fin 3) : f j l (φ j p) = μ⁻¹ • mfderiv (𝓡 3) (𝓡 3) (φ j) p (H.frame l p) :=
      congrArg (μ⁻¹ • ·) (pushedFrame_apply hp l)
    rw [hdφ j _ ((φ j).map_source hp), h1, h1]
    refine (twoForm_smul_smul (E := EuclideanSpace ℝ (Fin 3)) _ _ _ _).trans
      ((congrArg (μ⁻¹ ^ 2 * ·) (hγd j p ((h j).source_eq ▸ hp) _ _)).trans ?_)
    rw [H.field_apply]
    field_simp
  have hp0 : (0 : EuclideanSpace ℝ (Fin 3)) ∈ closedBall 0 H.core :=
    mem_closedBall_self H.core_pos.le
  -- the frames along the lines
  choose hWo ℓ hℓ hℓp using fun j => (h j).exists_isLineFrame (hσ j) hd hδ hμ (hν j)
  have hWV (j : Fin g ⊕ Fin g) (p : ℂ × ℝ) (hp : p ∈ W' j) : n j p ∉ V := fun h1 => by
    obtain ⟨i, hi⟩ := mem_iUnion.1 h1
    by_cases hne : i = j
    · obtain rfl := hne
      exact (h i).line_notMem p hp (image_mono (closedBall_subset_closedBall
        (H.le_radius 0 le_rfl)) hi)
    · exact disjoint_left.1 (hφn hne) (Or.inl (ht i hBc hi)) (Or.inr ⟨p, hp, rfl⟩)
  let A₁ : Set M := A₀ ∪ ⋃ j, closure (n j '' (W j ∩ {p | μ / 16 ≤ p.2}))
  have hA₁ : IsClosed A₁ := hA₀.union (isClosed_iUnion_of_finite fun j => isClosed_closure)
  have hA₁A : A₁ ⊆ interior A :=
    union_subset hA (iUnion_subset fun j => (h j).closure_subset_interior)
  have hVA : V ⊆ A₀ := iUnion_subset fun j => (ht j hBc).trans (h j).target_subset
  let W₁ (j : Fin g ⊕ Fin g) : Set (ℂ × ℝ) :=
    wideDomain δ μ (D j - μ * (b' + 1)) (-δ) (D j - μ * (d + 1))
  let K : Set M :=
    (interior A)ᶜ ∪ ⋃ j, (closure (n j '' W₁ j) ∪ φ j '' closedBall 0 (B + 1 / 2))
  have hK : IsClosed K := isOpen_interior.isClosed_compl.union
    (isClosed_iUnion_of_finite fun j => isClosed_closure.union (hc j (by linarith)))
  let U : Option ((Fin g ⊕ Fin g) ⊕ (Fin g ⊕ Fin g)) → Set M
    | none => A₁ᶜ
    | some (.inl j) => n j '' W j
    | some (.inr j) => (φ j).target
  let e : Option ((Fin g ⊕ Fin g) ⊕ (Fin g ⊕ Fin g)) → Fin 3 → (x : M) → TangentSpace (𝓡 3) x
    | none => F.frame
    | some (.inl j) => ℓ j
    | some (.inr j) => f j
  have h1 (j : Fin g ⊕ Fin g) (x : M) (hx : x ∉ A₁) (hxj : x ∈ n j '' W j) :
      HasSameLengths F.frame (ℓ j) x := by
    obtain ⟨p, hp, rfl⟩ := hxj
    have h2 : p.2 < μ / 16 := lt_of_not_ge fun h2 =>
      hx (Or.inr (mem_iUnion.2 ⟨j, subset_closure ⟨p, ⟨hp, h2⟩, rfl⟩⟩))
    exact ((h j).isLineStrip.isLineMap_iff (hσ' j) (hWW' j hp) rfl (hW j p hp) (hℓp j p hp).1).1
      ((h j).isLineMap p hp h2)
  have h2 (i j : Fin g ⊕ Fin g) (x : M) (hxi : x ∈ n i '' W i) (hx : x ∈ (φ j).target) :
      HasSameLengths (f j) (ℓ i) x := by
    obtain rfl := hij (Or.inr hxi) (Or.inl hx)
    obtain ⟨p, hp, rfl⟩ := hxi
    exact (h i).hasSameLengths p hp hx (ℓ i) (hℓp i p hp).1
  have hU (i) : IsOpen (U i) := by
    obtain _ | j | j := i
    exacts [hA₁.isOpen_compl, hWo j, (φ j).open_target]
  have he (i) : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (e i) (U i) := by
    obtain _ | j | j := i
    exacts [F.isFrame.mono (subset_univ _), hℓ j, hf j]
  have hee (i j) (x : M) (hx : x ∈ U i ∩ U j) : HasSameLengths (e i) (e j) x := by
    obtain ⟨hi, hj⟩ := hx
    obtain _ | i | i := i <;> obtain _ | j | j := j
    · exact hasSameLengths_refl F.isFrame (mem_univ x)
    · exact h1 j x hi hj
    · exact absurd (Or.inl ((h j).target_subset hj)) hi
    · exact (h1 i x hj hi).symm
    · obtain rfl := hij (Or.inr hi) (Or.inr hj)
      exact hasSameLengths_refl (hℓ i) hi
    · exact (h2 i j x hi hj).symm
    · exact absurd (Or.inl ((h i).target_subset hi)) hj
    · exact h2 j i x hj hi
    · obtain rfl := hij (Or.inl hi) (Or.inl hj)
      exact hasSameLengths_refl (hf i) hi
  have hKU : K ⊆ ⋃ i, U i := by
    refine union_subset (fun x hx => mem_iUnion.2 ⟨none, fun h => hx (hA₁A h)⟩)
      (iUnion_subset fun j => union_subset (fun x hx => ?_) fun x hx =>
        mem_iUnion.2 ⟨some (.inr j), ht j (by linarith) hx⟩)
    exact ((h j).closure_subset hx).elim (fun hx => mem_iUnion.2 ⟨some (.inl j), hx⟩)
      fun hx => mem_iUnion.2 ⟨some (.inr j), hx⟩
  have hVK : V ⊆ interior K := by
    refine iUnion_subset fun j => (image_mono (closedBall_subset_ball
      (show H.core < B + 1 / 2 by linarith))).trans (interior_maximal ?_ ?_)
    · exact (image_mono ball_subset_closedBall).trans
        (subset_union_of_subset_right (subset_iUnion_of_subset j subset_union_right) _)
    · exact (φ j).isOpen_image_of_subset_source isOpen_ball
        (ball_subset_closedBall.trans (hs j (by linarith)))
  have heβ (i) (x : M) (hx : x ∈ U i) (hxV : x ∉ V) :
      ∑ k, extDeriv (𝓡 3) β x ![e i (k + 1) x, e i (k + 2) x] ^ 2 = 1 := by
    obtain _ | j | j := i
    · rw [hdV x hxV, ← F.dotProduct_self x fun h => hx (Or.inl (hF h))]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [F.field_apply, sq]
    · rw [hdV x hxV]
      obtain ⟨p, hp, rfl⟩ := hx
      exact (hℓp j p hp).2.2
    · obtain ⟨p, hp, rfl⟩ := (φ j).image_source_eq_target.ge hx
      have h3 : H.core ≤ ‖p‖ := (not_le.1 fun h3 => hxV (mem_iUnion.2
        ⟨j, p, mem_closedBall_zero_iff.2 h3, rfl⟩)).le
      rw [← H.dotProduct_self p h3]
      refine Finset.sum_congr rfl fun k _ => ?_
      refine (congrArg (· ^ 2) (hfβ j p hp k)).trans ?_
      obtain h4 | h4 := hσ j <;> rw [h4] <;> ring
  have hβ0 (x : M) (hx : x ∉ V) : extDeriv (𝓡 3) β x ≠ 0 := fun h3 => hx (by
    rw [hdV x hx] at h3
    obtain ⟨i, h4⟩ := F.eq_of_field_eq_zero x (funext fun k => by
      rw [F.field_apply, h3]
      rfl)
    exact h4.elim (fun h4 => mem_iUnion.2 ⟨.inl i, 0, hp0, (h0 _).trans h4.symm⟩)
      fun h4 => mem_iUnion.2 ⟨.inr i, 0, hp0, (h0 _).trans h4.symm⟩)
  obtain ⟨Q, hQ, hQp, hQ0, hQe, hQ1, hQd⟩ := F.isPositiveFrame.exists_path_of_lengths hβ hU he hee
    hK hKU hV hVK heβ hβ0
  have hx1 {R : ℝ × M → Matrix (Fin 3) (Fin 3) ℝ}
      (hR : ∀ i j, ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞ fun p => R p i j) (i j : Fin 3) :
      ContMDiff (𝓡 3) 𝓘(ℝ) ∞ fun x => R (1, x) i j :=
    (hR i j).comp (contMDiff_const.prodMk contMDiff_id)
  have he₁ := F.isPositiveFrame.sum_smul (hx1 hQ) fun x => hQp (1, x)
  set e₁ : Fin 3 → (x : M) → TangentSpace (𝓡 3) x :=
    fun k x => ∑ j, Q (1, x) k j • F.frame j x with he₁'
  have hm (A Q : Matrix (Fin 3) (Fin 3) ℝ) (k : Fin 3) (x : M) :
      ∑ j, (A * Q) k j • F.frame j x = ∑ l, A k l • ∑ j, Q l j • F.frame j x := by
    simp only [Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, smul_smul]
    exact Finset.sum_comm
  -- the frame is that of the handles on smaller balls
  have hr {r : ℝ} (hr : r < B + 1) (j : Fin g ⊕ Fin g) :
      ((φ j).restr (ball 0 r)).source = ball 0 r := by
    rw [(φ j).restr_source' _ isOpen_ball]
    exact inter_eq_right.2 (ball_subset_closedBall.trans (hs j hr))
  have hBB : B + 1 / 2 < B + 1 := by linarith
  have hB0 : 0 < B := (nonneg_of_mem_closedBall hp0).trans_lt hB
  have hKf (j : Fin g ⊕ Fin g) (x : M) (hx : x ∈ ((φ j).restr (ball 0 (B + 1 / 2))).target) :
      HasSameLengths e₁ (f j) x := by
    obtain ⟨p, hp, rfl⟩ := ((φ j).restr (ball 0 (B + 1 / 2))).image_source_eq_target.ge hx
    exact hQe (some (.inr j)) _ ⟨Or.inr (mem_iUnion.2 ⟨j, Or.inr
      ⟨p, ball_subset_closedBall (hr hBB j ▸ hp), rfl⟩⟩), hx.1⟩
  obtain ⟨R, hR, hRr, hR0, hR1, hRf, hRe⟩ := he₁.exists_eq_on_balls
    (fun j => (h j).isSmoothChart.restr (ball 0 (B + 1 / 2))) hB0 (by linarith) (hr hBB)
    (fun i j hij => (hφn hij).mono (inter_subset_left.trans subset_union_left)
      (inter_subset_left.trans subset_union_left)) (fun j => (hf j).mono inter_subset_left)
    (fun j x hx => by
      have h3 : frameMatrix F.isFrame (f j) x = frameMatrix he₁.isFrame (f j) x * Q (1, x) :=
        frameMatrix_eq_of_forall_eq_sum_smul F.isFrame fun i =>
          (sum_frameMatrix_smul he₁.isFrame (f j) i x).symm.trans (hm _ _ i x).symm
      have h4 := hfp j x hx.1
      rw [h3, det_mul] at h4
      exact pos_of_mul_pos_left h4 (hQp (1, x)).le) hKf
  obtain ⟨he₂, he₂₁⟩ := he₁.rotate (hx1 hR) fun x => hRr (1, x)
  obtain ⟨N, hNe, hNβ⟩ := exists_exactField he₂ hβ
  have hNx (x : M) (k : Fin 3) : N.frame k x = ∑ l, R (1, x) k l • e₁ l x := by rw [hNe]
  have hA' (x : M) (hx : x ∉ A) (s : ℝ) : R (s, x) = 1 ∧ Q (s, x) = 1 := by
    have h3 : x ∉ interior A := fun h => hx (interior_subset h)
    refine ⟨hR1 s x fun j h4 => ?_, (hQ1 none x ⟨Or.inl h3, fun h => h3 (hA₁A h)⟩ 1 one_pos
      (by simpa using hasSameLengths_refl F.isFrame (mem_univ x)) s).trans (by simp)⟩
    exact h3 (hA ((h j).target_subset (ht j (by linarith) h4)))
  have hNφ (j : Fin g ⊕ Fin g) (p : EuclideanSpace ℝ (Fin 3)) (hp : p ∈ ball 0 B) (k : Fin 3) :
      N.frame k (φ j p) = f j k (φ j p) :=
    (hNx _ k).trans (hRf j _ ⟨p, ball_subset_closedBall hp, rfl⟩ k).symm
  have hNβ' (x : M) (hx : x ∉ V) : extDeriv (𝓡 3) N.form x = extDeriv (𝓡 3) F.form x :=
    by rw [hNβ, hdV x hx]
  have hU' (j : Fin g ⊕ Fin g) : wideDomain δ μ (D j - μ * (b' + 1)) (-δ) (D j) ⊆ W' j :=
    wideDomain_subset (by linarith) (by linarith) (by linarith) le_rfl
  have hφB (j : Fin g ⊕ Fin g) {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ ball 0 B) :
      p ∈ (φ j).source := hs j (by linarith) (ball_subset_closedBall hp)
  have hNH (j : Fin g ⊕ Fin g) (p : EuclideanSpace ℝ (Fin 3)) (hp : p ∈ ball 0 B) :
      N.field (φ j p) = zeroSign j • H.field p := funext fun k => by
    refine (N.field_apply _ k).trans (Eq.trans ?_ (hfβ j p (hφB j hp) k))
    rw [hNβ]
    exact congrArg₂ (fun v v' => extDeriv (𝓡 3) β (φ j p) ![v, v']) (hNφ j p hp _) (hNφ j p hp _)
  -- the path of frames
  have hRQ (i j : Fin 3) : ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞ fun p => (R p * Q p) i j := by
    simp only [Matrix.mul_apply]
    exact contMDiff_finsetSum fun k _ => (hR i k).mul (hQ k j)
  have hRQ1 (p : ℝ × M) : 0 < (R p * Q p).det := by
    rw [det_mul, (hRr p).2, one_mul]
    exact hQp p
  have hRQ0 (x : M) : R (0, x) * Q (0, x) = 1 :=
    (congrArg₂ (· * ·) (hR0 x) (hQ0 x)).trans (one_mul 1)
  have hRQe (i : Fin 3) (x : M) : N.frame i x = ∑ j, (R (1, x) * Q (1, x)) i j • F.frame j x :=
    (hNx x i).trans (hm _ _ i x).symm
  have hZ (j : Fin g ⊕ Fin g) : ∃ c : ℝ → ℝ, (∀ s, 0 < c s) ∧
      ∀ᶠ x in 𝓝 (φ j 0), ∀ s, R (s, x) * Q (s, x) = c s • 1 := by
    obtain ⟨r, hr, h3⟩ := hφF j
    have h4 : (0 : EuclideanSpace ℝ (Fin 3)) ∈ (φ j).source := hφB j (mem_ball_self hB0)
    have h5 : ∀ᶠ x in 𝓝 (φ j 0), (∀ k, f j k x = (μ⁻¹ * r) • F.frame k x) ∧ ∀ s, Q (s, x) =
        √(1 - s.smoothTransition + s.smoothTransition * (μ⁻¹ * r) ^ 2) • 1 := by
      rw [← (φ j).map_nhds_eq h4, Filter.eventually_map]
      filter_upwards [h3, ball_mem_nhds 0 hB0] with p hp hpB
      have hpj := hφB j hpB
      have h5 (k : Fin 3) : f j k (φ j p) = (μ⁻¹ * r) • F.frame k (φ j p) :=
        (congrArg (μ⁻¹ • ·) ((pushedFrame_apply hpj k).trans (hp k))).trans (smul_smul _ _ _)
      have h6 := (φ j).map_source hpj
      refine ⟨h5, hQ1 (some (.inr j)) _ ⟨Or.inr (mem_iUnion.2 ⟨j, Or.inr ⟨p, ?_, rfl⟩⟩), h6⟩ _
        (mul_pos (inv_pos.2 hμ) hr) fun a b hab =>
          hasSameLengths_refl (hf j) h6 a b
            (hab.trans (Finset.sum_congr rfl fun k _ => congrArg (b k • ·) (h5 k).symm))⟩
      exact ball_subset_closedBall (ball_subset_ball (by linarith) hpB)
    have h6 := hRe j (h5.mono fun x hx k => (hx.1 k).trans (by
      simp [he₁', hx.2, Matrix.one_apply, Real.sqrt_sq (mul_pos (inv_pos.2 hμ) hr).le]))
    refine ⟨_, fun s => ?_, (h5.and h6).mono fun x hx s => by rw [hx.1.2, hx.2, one_mul]⟩
    refine (Real.sqrt_nonneg _).lt_of_ne fun h7 => (hQp (s, φ j 0)).ne' ?_
    rw [h5.self_of_nhds.2, ← h7, zero_smul, det_zero]
  refine ⟨{
    toExactField := N
    handle j := (φ j).restr (ball 0 B)
    line := n
    delay := D
    reach := b' + 1
    frame_eq x hx k := ?_
    form_eq x hx := ?_
    abs_form_sub_le x u hu := ?_
    exists_path := ⟨fun p => R p * Q p, hRQ, hRQ1, hRQ0, hRQe, fun s x hx =>
      (congrArg₂ (· * ·) (hA' x hx s).1 (hA' x hx s).2).trans (one_mul 1)⟩
    vector_ne x hx k hk hxk := hx ?_
    isScaled j := ⟨(h j).isSmoothChart.restr _, hr (by linarith) j, fun p hp k => ?_, hNH j⟩
    handle_zero := h0
    handle_subset j :=
      inter_subset_left.trans (((h j).target_subset.trans hA).trans interior_subset)
    exists_page_eq_axis j := (h j).exists_page_eq_axis
    dotProduct_self x hx := ?_
    lt_delay j := (h j).lt_delay
    turn_eq j := (h j).turn_eq
    exp_le j := (h j).exp_le
    height_eq_zero j := (h j).height_eq_zero
    page_mem j := (h j).page_mem
    line_eq_page j := (h j).line_eq_page
    line_eq_handle j := (h j).line_eq_handle
    isLineStrip_wide j := ((h j).isLineStrip.mono (isOpen_wideDomain _ _ _ _ _) (hU' j)).congr
      fun p hp => hNβ' _ (hWV j p (hU' j hp))
    isLineMap_wide j p hp := ?_
    exists_page_eq_line_wide j p hp := (h j).exists_page_eq_line p (hU' j hp)
    line_mem_wide j p hp := (h j).line_mem p (hU' j hp)
    line_notMem_wide j p hp := (h j).line_notMem p (hU' j hp)
    disjoint_wide i j hij := (hφn hij).mono
      (union_subset_union inter_subset_left (image_mono (hU' i)))
      (union_subset_union inter_subset_left (image_mono (hU' j))) }, rfl, fun _ _ => rfl, rfl, rfl,
    fun p => R p * Q p, hRQ, hRQ1, hRQ0, hRQe, by rintro _ ⟨j, rfl⟩; exact hZ j⟩
  · simp [hNx, he₁', hA' x hx, Matrix.one_apply]
  · rw [hNβ]
    refine hβV x fun h => ?_
    obtain ⟨j, hj⟩ := mem_iUnion.1 h
    exact hx j hj
  · rw [hNβ]
    by_cases hxV : x ∈ V
    · obtain ⟨j, hj⟩ := mem_iUnion.1 hxV
      have h3 := congrArg (fun η => η fun _ => F.vector u x) (hβφ j x (ht j hBc hj))
      refine (congrArg (|· - _|) h3).trans_le ?_
      exact (congrArg abs (add_sub_cancel_left _ _)).trans_le (hγμ j x u hu)
    · rw [hβV x hxV, sub_self, abs_zero]
      exact hμ.le
  · have hx0 : N.vector (N.field x) x = 0 → N.field x = 0 := fun h3 => by
      rwa [← N.coord_symm_apply, LinearEquiv.map_eq_zero_iff] at h3
    by_cases hxV : x ∈ V
    · obtain ⟨j, p, hp, rfl⟩ := mem_iUnion.1 hxV
      have hpB := closedBall_subset_ball hB hp
      obtain ⟨c, hc, h3⟩ := hv j p (ball_subset_ball (by linarith) hpB)
      have h4 (k : Fin 3) : N.frame k (φ j p) = μ⁻¹ • mfderiv (𝓡 3) (𝓡 3) (φ j) p (H.frame k p) :=
        (hNφ j p hpB k).trans (congrArg (μ⁻¹ • ·) (pushedFrame_apply (hφB j hpB) k))
      have h5 : N.vector (N.field (φ j p)) (φ j p) =
          (zeroSign j / μ) • mfderiv (𝓡 3) (𝓡 3) (φ j) p (H.vector (H.field p) p) := by
        simp only [ExactField.vector, h4, hNH j p hpB, map_sum, map_smul, Pi.smul_apply,
          smul_eq_mul, Finset.smul_sum, smul_smul]
        refine Finset.sum_congr rfl fun k _ => ?_
        congr 1
        ring
      have h6 : H.vector (H.field p) p = -(k * (c * μ)) • !₂[p 0, p 1, -2 * p 2] := by
        refine (h j).isSmoothChart.mdifferentiable.mfderiv_injective (hφB j hpB) ?_
        refine Eq.trans ?_ (map_smul _ _ _).symm
        rw [h5, h3, smul_smul] at hxk
        have h6 : zeroSign j * zeroSign j = 1 := by rcases hσ j with h | h <;> rw [h] <;> norm_num
        have h7 := congrArg ((zeroSign j * μ) • ·) hxk
        simp only [smul_smul] at h7
        convert h7 using 1
        · rw [show zeroSign j * μ * (zeroSign j / μ) = 1 by field_simp; linarith, one_smul]
        · congr 1
          linear_combination k * c * μ * h6
      rw [hNH j p hpB, H.eq_zero_of_vector_eq_smul (by positivity) h6, H.field_zero, smul_zero]
    · obtain ⟨c, hc, h3⟩ := ExactField.exists_vector_eq_smul_vector (hNβ' x hxV)
      refine hx0 ?_
      have h4 : (c + k) • F.vector (F.field x) x = 0 := by
        rw [add_smul, ← h3, hxk, neg_smul, neg_add_cancel]
      rw [h3, (smul_eq_zero.1 h4).resolve_left (by positivity), smul_zero]
  · refine Eq.trans ?_ (congrArg (μ • ·) (hNφ j p hp k)).symm
    refine Eq.trans ?_ (smul_inv_smul₀ hμ.ne' _).symm
    exact (pushedFrame_apply (hφB j hp) k).symm
  · have hxV : x ∉ V := fun h => by
      obtain ⟨j, hj⟩ := mem_iUnion.1 h
      exact hx j hj
    refine Eq.trans ?_ (((he₂₁ x).sum_extDeriv_sq he₂.isFrame he₁.isFrame β).trans (hQd x hxV))
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [N.field_apply, hNβ, hNe, sq]
  · have hpW : p ∈ W j := wideDomain_subset (by linarith) (by linarith) (by linarith) le_rfl hp
    refine ((h j).isLineStrip.isLineMap_iff (hσ' j) (hWW' j hpW) (hNβ' _ (hWV j _ (hWW' j hpW)))
      (hW j _ hpW) (hℓp j _ hpW).1).2 ?_
    rw [hNe]
    exact (he₂₁ _).trans he₁.isFrame (mem_univ _) (hQe (some (.inl j)) _ ⟨Or.inr
      (mem_iUnion.2 ⟨j, Or.inl (subset_closure ⟨p, hp, rfl⟩)⟩), p, hpW, rfl⟩)

end SeibergWitten.HeegaardPlug
