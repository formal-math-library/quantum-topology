import Canon.Lemmas.BordismPresentation.StringNet.Closed.WindowStrand
import Canon.Lemmas.BordismPresentation.StringNet.Marked.CrossResolution
import Canon.Lemmas.BordismPresentation.StringNet.Normal.DualExit
import Canon.Lemmas.Port.Topology.InverseOn

/-!
# Two turns of a strand

A strand that is turned round twice is a strand: when a graph lies, in a disc, on a vertical line
and has there two vertices, one at which both edges end and one at which both start, coloured by
coevaluations, then it has in this disc the value of a straight strand.

## Main definitions

* `RefinedNotions.StringNet.IsZigzag`: a graph on a vertical line with two vertices.

## Main results

* `RefinedNotions.StringNet.IsZigzag.hasValue`: its value is the composite of the two colours.
* `RefinedNotions.StringNet.IsZigzag.hasValue_up`: a strand that runs upwards with the colour `Xᘁ`.
* `RefinedNotions.StringNet.IsZigzag.hasValue_down`: a strand that runs downwards with the colour `X`.
-/

open CategoryTheory MonoidalCategory Set
open BordismPresentation.StringNet BordismPresentation.StringNets
open scoped Manifold ComplexConjugate

universe s v u

namespace RefinedNotions.StringNet

section Colours

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C]

/-- Two turns of a strand with the colour `Xᘁ` are a strand. -/
theorem glueLines_turnOn_dual (X : C) :
    glueLines [((Xᘁ : C), true)] [(X, true)] [((Xᘁ : C), false)] (turnOn (X, false))
      (turnOn ((Xᘁ : C), true)) = turnOn ((Xᘁ : C), true) := by
  have key := linePairing.unbend_bend (X := [(X, true)]) (V := [((Xᘁ : C), false)]) rfl
    (turnOn ((Xᘁ : C), true))
  rw [Autonomous.castIso_refl] at key
  refine (glueLines_eq _ _ _ _ _ rfl rfl rfl).trans (Eq.trans ?_ (key.trans (Category.comp_id _)))
  rw [turnOn_false_eq_cup]
  rfl

/-- Two turns of a strand with the colour `X` are a strand. -/
theorem glueLines_dual_turnOn (X : C) :
    glueLines [(X, false)] [((Xᘁ : C), false)] [(X, true)] (turnOn ((Xᘁ : C), true))
      (turnOn (X, false)) = turnOn (X, false) := by
  have key := linePairing.unbend_bend (X := [((Xᘁ : C), false)]) (V := [(X, true)]) rfl
    (turnOn (X, false))
  rw [Autonomous.castIso_refl] at key
  refine (glueLines_eq _ _ _ _ _ rfl rfl rfl).trans (Eq.trans ?_ (key.trans (Category.comp_id _)))
  rw [turnOn_eq_cup]
  rfl

/-- A strand read from its other end. -/
theorem rotateLine_turnOn (X : C) :
    rotateLine (X, false) [(X, true)] (turnOn (X, false)) = turnOn (X, true) := by
  refine (rotateLine_eq _ _ _ rfl rfl).trans ?_
  rw [turnOn_false_eq_cup]
  exact (linePairing.idv_flip (X, true) rfl rfl rfl).trans
    ((Category.comp_id _).trans (turnOn_eq_cup X).symm)

end Colours

/-- The upper end, the left end of the cut and the lower end go counterclockwise. -/
theorem pairwise_arg_cut {x c : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (hc : c ∈ Ioo (0 : ℝ) 1) :
    ([(⟨x, 1⟩ : ℂ), ⟨0, c⟩, ⟨x, 0⟩].map fun z =>
      Complex.arg (-((z - ⟨x, c⟩) / (⟨1, c⟩ - ⟨x, c⟩)))).Pairwise (· < ·) := by
  have hx1 : 0 < 1 - x := sub_pos.2 hx.2
  have key : ∀ z : ℂ, Complex.arg (-((z - ⟨x, c⟩) / (⟨1, c⟩ - ⟨x, c⟩))) =
      Complex.arg (⟨x, c⟩ - z) := fun z => by
    have e0 : (⟨1, c⟩ : ℂ) - ⟨x, c⟩ = ((1 - x : ℝ) : ℂ) := by apply Complex.ext <;> simp
    rw [e0, ← neg_div, neg_sub, div_eq_inv_mul, ← Complex.ofReal_inv,
      Complex.arg_real_mul _ (inv_pos.2 hx1)]
  have e1 : (⟨x, c⟩ : ℂ) - ⟨x, 1⟩ = ((1 - c : ℝ) : ℂ) * -Complex.I := by
    apply Complex.ext <;> simp
  have e2 : (⟨x, c⟩ : ℂ) - ⟨0, c⟩ = (x : ℂ) := by apply Complex.ext <;> simp
  have e3 : (⟨x, c⟩ : ℂ) - ⟨x, 0⟩ = (c : ℂ) * Complex.I := by apply Complex.ext <;> simp
  simp only [List.map_cons, List.map_nil, key, e1, e2, e3,
    Complex.arg_real_mul _ (sub_pos.2 hc.2), Complex.arg_real_mul _ hc.1, Complex.arg_neg_I,
    Complex.arg_I, Complex.arg_ofReal_of_nonneg hx.1.le]
  simp [Real.pi_pos]

section Path

variable {S : Type s} [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S} {U : Set S} {h : ℂ → S}
  {γ : ℝ → S} {x a b c T : ℝ}

/-- The height of a path on the vertical line over `x` in a disc. -/
theorem exists_lineHeight (hd : IsEmbeddedDisc σ U h) {s : Set ℝ} (hγ : ContinuousOn γ s)
    (hl : ∀ t ∈ s, γ t ∈ h '' {z ∈ unitSquare | z.re = x}) :
    ∃ y : ℝ → ℝ, ContinuousOn y s ∧
      ∀ t ∈ s, (⟨x, y t⟩ : ℂ) ∈ unitSquare ∧ γ t = h ⟨x, y t⟩ := by
  refine ⟨fun t => (Function.invFunOn h unitSquare (γ t)).im,
    Complex.continuous_im.comp_continuousOn ((Port.continuousOn_invFunOn isCompact_unitSquare
      (continuousOn_disc hd) hd.injOn).comp hγ fun t ht => image_mono (sep_subset _ _) (hl t ht)),
    fun t ht => ?_⟩
  obtain ⟨z, ⟨hz, hzx⟩, e⟩ := hl t ht
  have hz' : (⟨x, z.im⟩ : ℂ) = z := Complex.ext hzx.symm rfl
  simp only [← e, invFunOn_disc_eq hd hz, hz']
  exact ⟨hz, trivial⟩

/-- An injective path on the line runs along it. -/
theorem exists_lineArm (hd : IsEmbeddedDisc σ U h) (hT : 0 ≤ T) (hγ : ContinuousOn γ (Icc 0 T))
    (hi : InjOn γ (Icc 0 T)) (hl : ∀ t ∈ Icc 0 T, γ t ∈ h '' {z ∈ unitSquare | z.re = x})
    (ha : (⟨x, a⟩ : ℂ) ∈ unitSquare) (hb : (⟨x, b⟩ : ℂ) ∈ unitSquare) (h0 : γ 0 = h ⟨x, a⟩)
    (h1 : γ T = h ⟨x, b⟩) (hc : c ∈ uIcc a b) (hca : c ≠ a) :
    ∃ ψ : ℝ → ℝ, ψ 0 = 0 ∧ StrictMonoOn ψ (Icc 0 1) ∧ ContinuousOn ψ (Icc 0 1) ∧
      MapsTo ψ (Icc 0 1) (Icc 0 T) ∧ ∀ t ∈ Icc (0 : ℝ) 1,
        γ (ψ t) = h ((1 - t : ℝ) * ⟨x, a⟩ + (t : ℝ) * ⟨x, c⟩) := by
  obtain ⟨y, hy, hyl⟩ := exists_lineHeight hd hγ hl
  have h0T : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT⟩
  have hTT : T ∈ Icc 0 T := ⟨hT, le_rfl⟩
  have hy0 : y 0 = a :=
    congrArg Complex.im (hd.injOn (hyl 0 h0T).1 ha ((hyl 0 h0T).2.symm.trans h0))
  have hyT : y T = b :=
    congrArg Complex.im (hd.injOn (hyl T hTT).1 hb ((hyl T hTT).2.symm.trans h1))
  -- the line from the height `a` to the height `c`
  let δ : ℝ → ℂ := fun t => (1 - t : ℝ) * ⟨x, a⟩ + (t : ℝ) * ⟨x, c⟩
  have hδ : ∀ t, δ t = ⟨x, a + t * (c - a)⟩ := fun t => by
    apply Complex.ext <;> simp [δ] <;> ring
  have hδc : Continuous δ := by fun_prop
  have hsurj : ∀ t ∈ Icc (0 : ℝ) 1, ∃ r ∈ Icc 0 T, γ r = h (δ t) ∧ δ t ∈ unitSquare :=
    fun t ht => by
    have hu : a + t * (c - a) ∈ uIcc (y 0) (y T) := by
      rw [hy0, hyT]
      rcases le_total a b with hab | hab
      · rw [uIcc_of_le hab] at hc ⊢
        exact ⟨by nlinarith [ht.1, hc.1], by nlinarith [ht.2, hc.1, hc.2]⟩
      · rw [uIcc_of_ge hab] at hc ⊢
        exact ⟨by nlinarith [ht.2, hc.1, hc.2], by nlinarith [ht.1, hc.2]⟩
    obtain ⟨r, hr, e⟩ := intermediate_value_uIcc (by rwa [uIcc_of_le hT]) hu
    rw [uIcc_of_le hT] at hr
    rw [hδ, ← e]
    exact ⟨r, hr, (hyl r hr).2, (hyl r hr).1⟩
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, h (δ t) ∈ γ '' Icc 0 T := fun t ht =>
    let ⟨r, hr, e, _⟩ := hsurj t ht
    ⟨r, hr, e⟩
  have hsq : MapsTo δ (Icc 0 1) unitSquare := fun t ht =>
    let ⟨_, _, _, e⟩ := hsurj t ht
    e
  let ψ : ℝ → ℝ := Function.invFunOn γ (Icc 0 T) ∘ h ∘ δ
  have hψ : ∀ t ∈ Icc (0 : ℝ) 1, ψ t ∈ Icc 0 T ∧ γ (ψ t) = h (δ t) := fun t ht =>
    ⟨Function.invFunOn_mem (hmem t ht), Function.invFunOn_eq (hmem t ht)⟩
  have h00 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hψ0 : ψ 0 = 0 := hi (hψ 0 h00).1 h0T (by
    rw [(hψ 0 h00).2, h0, hδ, zero_mul, add_zero])
  have hψc : ContinuousOn ψ (Icc 0 1) := (Port.continuousOn_invFunOn isCompact_Icc hγ hi).comp
    ((continuousOn_disc hd).comp hδc.continuousOn hsq) hmem
  have hψi : InjOn ψ (Icc 0 1) := fun t ht t' ht' e => by
    have h2 := hd.injOn (hsq ht) (hsq ht') ((hψ t ht).2.symm.trans (e ▸ (hψ t' ht').2))
    rw [hδ, hδ] at h2
    have h3 : a + t * (c - a) = a + t' * (c - a) := congrArg Complex.im h2
    exact mul_right_cancel₀ (sub_ne_zero.2 hca) (add_left_cancel h3)
  exact ⟨ψ, hψ0, hψc.strictMonoOn_of_injOn_Icc zero_le_one
    (hψ0.trans_le (hψ 1 ⟨zero_le_one, le_rfl⟩).1.1) hψi, hψc, fun t ht => (hψ t ht).1,
    fun t ht => (hψ t ht).2⟩

/-- A path that starts on the line and does not run towards the height `b` leaves the square on the
other side. -/
theorem exists_lineExit (hd : IsEmbeddedDisc σ U h) (hγ : ContinuousOn γ (Icc 0 1))
    (hl : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ h '' unitSquare → γ t ∈ h '' {z ∈ unitSquare | z.re = x})
    (hx : x ∈ Ioo (0 : ℝ) 1) (ha : a ∈ Ioo (0 : ℝ) 1) (hb : b ∈ Ioo (0 : ℝ) 1)
    (h0 : γ 0 = h ⟨x, a⟩) (h1 : γ 1 ∈ h '' unitSquare → γ 1 = h ⟨x, b⟩)
    (hgap : ∀ t ∈ Icc (0 : ℝ) 1, γ t ≠ h ⟨x, (a + b) / 2⟩) :
    ∃ T ∈ Ioo (0 : ℝ) 1, (∀ t ∈ Icc 0 T, γ t ∈ h '' {z ∈ unitSquare | z.re = x}) ∧
      γ T = h ⟨x, if a < b then 0 else 1⟩ := by
  have hsq : ∀ {y : ℝ}, y ∈ Ioo (0 : ℝ) 1 → (⟨x, y⟩ : ℂ) ∈ openUnitSquare := fun hy => ⟨hx, hy⟩
  have h00 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hO : IsOpen (h '' openUnitSquare) := isOpen_image_disc hd isOpen_openUnitSquare Subset.rfl
  have hC : IsClosed (h '' unitSquare) :=
    (isCompact_unitSquare.image_of_continuousOn (continuousOn_disc hd)).isClosed
  -- the path does not reach the other side of the middle height
  have key : ∀ {T : ℝ}, T ∈ Icc (0 : ℝ) 1 → ∀ {q : ℝ}, (⟨x, q⟩ : ℂ) ∈ unitSquare → γ T = h ⟨x, q⟩ →
      (∀ t ∈ Icc 0 T, γ t ∈ h '' {z ∈ unitSquare | z.re = x}) → (a + b) / 2 ∉ uIcc a q :=
    fun {T} hT {q} hq hTq hin hm => by
    have hsub : Icc 0 T ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc_right hT.2
    obtain ⟨y, hy, hyl⟩ := exists_lineHeight hd (hγ.mono hsub) hin
    have h0T : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.1⟩
    have hTT : T ∈ Icc 0 T := ⟨hT.1, le_rfl⟩
    have hy0 : y 0 = a := congrArg Complex.im (hd.injOn (hyl 0 h0T).1
      (openUnitSquare_subset (hsq ha)) ((hyl 0 h0T).2.symm.trans h0))
    have hyT : y T = q := congrArg Complex.im (hd.injOn (hyl T hTT).1 hq
      ((hyl T hTT).2.symm.trans hTq))
    rw [← hy0, ← hyT] at hm
    obtain ⟨r, hr, e⟩ := intermediate_value_uIcc (by rwa [uIcc_of_le hT.1]) hm
    rw [uIcc_of_le hT.1] at hr
    exact hgap r (hsub hr) ((hyl r hr).2.trans (by rw [e, hy0]))
  let A : Set ℝ := Icc 0 1 ∩ γ ⁻¹' (h '' openUnitSquare)ᶜ
  have hA : IsClosed A := hγ.preimage_isClosed_of_isClosed isClosed_Icc hO.isClosed_compl
  have hne : A.Nonempty := by
    by_contra hn
    have hin : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ h '' unitSquare := fun t ht =>
      image_mono openUnitSquare_subset (by_contra fun h' => hn ⟨t, ht, h'⟩)
    refine key h11 (openUnitSquare_subset (hsq hb)) (h1 (hin 1 h11))
      (fun t ht => hl t ht (hin t ht)) ?_
    rcases le_total a b with hab | hab
    · rw [uIcc_of_le hab]
      constructor <;> linarith
    · rw [uIcc_of_ge hab]
      constructor <;> linarith
  have hbd : BddBelow A := ⟨0, fun t ht => ht.1.1⟩
  obtain ⟨hT, hTO⟩ : sInf A ∈ A := hA.csInf_mem hne hbd
  set T := sInf A
  have hT0 : 0 < T := hT.1.lt_of_ne fun e => hTO (by
    rw [← e, h0]
    exact mem_image_of_mem h (hsq ha))
  have hlt : ∀ t ∈ Ico 0 T, γ t ∈ h '' unitSquare := fun t ht =>
    image_mono openUnitSquare_subset (by_contra fun h' =>
      (csInf_le hbd (show t ∈ A from ⟨⟨ht.1, ht.2.le.trans hT.2⟩, h'⟩)).not_gt ht.2)
  have hin : ∀ t ∈ Icc 0 T, γ t ∈ h '' unitSquare := fun t ht => by
    have hB : IsClosed (Icc 0 T ∩ γ ⁻¹' (h '' unitSquare)) :=
      (hγ.mono (Icc_subset_Icc_right hT.2)).preimage_isClosed_of_isClosed isClosed_Icc hC
    have hsub : Ico 0 T ⊆ Icc 0 T ∩ γ ⁻¹' (h '' unitSquare) := fun r hr =>
      ⟨Ico_subset_Icc_self hr, hlt r hr⟩
    exact (closure_minimal hsub hB ((closure_Ico hT0.ne).superset ht)).2
  have hline : ∀ t ∈ Icc 0 T, γ t ∈ h '' {z ∈ unitSquare | z.re = x} := fun t ht =>
    hl t ⟨ht.1, ht.2.trans hT.2⟩ (hin t ht)
  obtain ⟨⟨x', q⟩, ⟨hq, rfl⟩, e⟩ := hline T ⟨hT0.le, le_rfl⟩
  have hqO : q ∉ Ioo (0 : ℝ) 1 := fun hq' => hTO (e ▸ mem_image_of_mem h (hsq hq'))
  have hT1 : T < 1 := hT.2.lt_of_ne fun e1 => hqO (by
    have h2 := e.trans (e1 ▸ h1 (e1 ▸ hin T ⟨hT0.le, le_rfl⟩))
    have h3 := congrArg Complex.im (hd.injOn hq (openUnitSquare_subset (hsq hb)) h2)
    exact (show q = b from h3) ▸ hb)
  refine ⟨T, ⟨hT0, hT1⟩, hline, e.symm.trans (congrArg h (Complex.ext rfl ?_))⟩
  have hk := key hT hq e.symm hline
  have hq1 : q ∈ Icc (0 : ℝ) 1 := hq.2
  rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hq1 with rfl | rfl | hq2
  · split_ifs with hlt'
    · rfl
    · refine absurd ?_ hk
      rw [uIcc_of_ge ha.1.le]
      constructor <;> linarith [ha.1, hb.1, not_lt.1 hlt']
  · split_ifs with hlt'
    · refine absurd ?_ hk
      rw [uIcc_of_le ha.2.le]
      constructor <;> linarith [ha.2, hb.2]
    · rfl
  · exact absurd hq2 hqO

end Path

section Graph

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {S : Type s}
  {h : ℂ → S} {x : ℝ}

/-- Points of a vertical segment. -/
theorem mem_segment_line {x a b c : ℝ} (hc : c ∈ uIcc a b) :
    (⟨x, c⟩ : ℂ) ∈ segment ℝ (⟨x, a⟩ : ℂ) ⟨x, b⟩ := by
  rw [← segment_eq_uIcc] at hc
  obtain ⟨p, q, hp, hq, hpq, rfl⟩ := hc
  exact ⟨p, q, hp, hq, hpq, Complex.ext (by simp [← add_mul, hpq]) (by simp)⟩

/-- A vertex with two legs along the vertical line is a star in a piece of the square. -/
theorem isStar_of_line {G : GraphData C S} (hi : InjOn h unitSquare) {Q : Set ℂ}
    (hQ : Q ⊆ unitSquare) {w : Fin G.numVertices} {y p q : ℝ} (hm : (⟨x, y⟩ : ℂ) ∈ interior Q)
    (hp : (⟨x, p⟩ : ℂ) ∈ frontier Q) (hq : (⟨x, q⟩ : ℂ) ∈ frontier Q)
    (hseg : ∀ z : ℝ, (⟨x, z⟩ : ℂ) ∈ Q → z ∈ uIcc y p ∨ z ∈ uIcc y q)
    (hw : G.vertex w = h ⟨x, y⟩) (huniq : ∀ w', G.vertex w' ∈ h '' Q → w' = w)
    (hs : G.support ∩ h '' unitSquare ⊆ h '' {z ∈ unitSquare | z.re = x})
    {α β : Fin G.numEdges × Bool} (hαβ : G.halfEdges w = [α, β])
    (hα : ∃ ψ : ℝ → ℝ, ψ 0 = 0 ∧ StrictMonoOn ψ (Icc 0 1) ∧ ContinuousOn ψ (Icc 0 1) ∧
      MapsTo ψ (Icc 0 1) (Icc 0 1) ∧ ∀ t ∈ Icc (0 : ℝ) 1,
        G.germ α (ψ t) = h ((1 - t : ℝ) * ⟨x, y⟩ + (t : ℝ) * ⟨x, p⟩))
    (hβ : ∃ ψ : ℝ → ℝ, ψ 0 = 0 ∧ StrictMonoOn ψ (Icc 0 1) ∧ ContinuousOn ψ (Icc 0 1) ∧
      MapsTo ψ (Icc 0 1) (Icc 0 1) ∧ ∀ t ∈ Icc (0 : ℝ) 1,
        G.germ β (ψ t) = h ((1 - t : ℝ) * ⟨x, y⟩ + (t : ℝ) * ⟨x, q⟩)) :
    G.IsStar h Q w ⟨x, y⟩ [⟨x, p⟩, ⟨x, q⟩] := by
  refine ⟨hm, by simpa using ⟨hp, hq⟩, by simp [hαβ], hw, fun i a z ha hz => ?_, huniq,
    fun e t ht het => ?_⟩
  · rw [hαβ] at ha
    match i with
    | 0 =>
      obtain rfl := Option.some.inj ha
      obtain rfl := Option.some.inj hz
      exact hα
    | 1 =>
      obtain rfl := Option.some.inj ha
      obtain rfl := Option.some.inj hz
      exact hβ
    | i + 2 => simp at hz
  · obtain ⟨z, hz, e'⟩ := het
    obtain ⟨z', ⟨hz', rfl⟩, e''⟩ := hs ⟨edge_mem_support G e ht, z, hQ hz, e'⟩
    obtain rfl : z' = z := hi hz' (hQ hz) (e''.trans e'.symm)
    rw [← e']
    exact (hseg z'.im hz).elim
      (fun h' => ⟨_, List.mem_cons_self, mem_image_of_mem h (mem_segment_line h')⟩)
      fun h' => ⟨_, List.mem_cons_of_mem _ List.mem_cons_self,
        mem_image_of_mem h (mem_segment_line h')⟩

variable [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S} {U U' : Set S}

omit [T2Space S] in
/-- The half-edges at a vertex start there. -/
theorem germ_start (G : ColouredGraph C σ U') {w : Fin G.numVertices} {α : Fin G.numEdges × Bool}
    (hα : α ∈ G.halfEdges w) : G.germ α 0 = G.vertex w := by
  obtain ⟨e, _ | _⟩ := α
  · obtain rfl : G.target e = w := (G.mem_halfEdges w (e, false)).1 hα
    simpa [GraphData.germ] using G.edge_one e
  · obtain rfl : G.source e = w := (G.mem_halfEdges w (e, true)).1 hα
    simpa [GraphData.germ] using G.edge_zero e

omit [T2Space S] in
/-- A half-edge ends where the other half-edge of its edge starts. -/
theorem germ_stop (G : ColouredGraph C σ U') {w : Fin G.numVertices} {α : Fin G.numEdges × Bool}
    (hα : (α.1, !α.2) ∈ G.halfEdges w) : G.germ α 1 = G.vertex w := by
  rw [← germ_start G hα]
  cases h : α.2 <;> simp [GraphData.germ, h]

omit [T2Space S] in
/-- Every half-edge ends at a vertex. -/
theorem exists_mem_halfEdges (G : ColouredGraph C σ U') (α : Fin G.numEdges × Bool) :
    ∃ w, (α.1, !α.2) ∈ G.halfEdges w := by
  obtain ⟨e, _ | _⟩ := α
  exacts [⟨G.source e, (G.mem_halfEdges _ (e, true)).2 rfl⟩,
    ⟨G.target e, (G.mem_halfEdges _ (e, false)).2 rfl⟩]

omit [T2Space S] in
/-- An inner point of a half-edge is on its edge alone, at one time. -/
theorem eq_of_germ_eq (G : ColouredGraph C σ U') {α β : Fin G.numEdges × Bool} {t t' : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) (ht' : t' ∈ Icc (0 : ℝ) 1) (e : G.germ α t = G.germ β t') :
    β.1 = α.1 ∧ (β.2 = α.2 → t' = t) := by
  have h1 : cond α.2 t (1 - t) ∈ Ioo (0 : ℝ) 1 := by
    cases α.2
    exacts [⟨sub_pos.2 ht.2, sub_lt_self _ ht.1⟩, ht]
  have h2 : cond β.2 t' (1 - t') ∈ Icc (0 : ℝ) 1 := by
    cases β.2
    exacts [⟨sub_nonneg.2 ht'.2, sub_le_self _ ht'.1⟩, ht']
  obtain ⟨h3, h4⟩ := eq_of_edge_eq G h1 h2 e
  refine ⟨h3, fun h5 => ?_⟩
  rw [h5] at h4
  cases h : α.2
  · simpa [h] using h4
  · simpa [h] using h4

omit [T2Space S] in
/-- A half-edge does not meet itself before its end. -/
theorem injOn_germ (G : ColouredGraph C σ U') (α : Fin G.numEdges × Bool) :
    InjOn (G.germ α) (Ico 0 1) := fun t ht t' ht' e => by
  rcases ht.1.eq_or_lt with rfl | h0
  · rcases ht'.1.eq_or_lt with rfl | h0'
    · rfl
    · exact (eq_of_germ_eq G ⟨h0', ht'.2⟩ (Ico_subset_Icc_self ht) e.symm).2 rfl
  · exact ((eq_of_germ_eq G ⟨h0, ht.2⟩ (Ico_subset_Icc_self ht') e).2 rfl).symm

/-- In the disc `h` the graph lies on the vertical line over `x` and has there two vertices: `p` at
the height `a` and `q` at the height `b`. The edge `e` between them stays in the disc. -/
structure IsZigzag (G : GraphData C S) (h : ℂ → S) (x a b : ℝ) (p q : Fin G.numVertices)
    (e : Fin G.numEdges) : Prop where
  /-- The line is inside the square. -/
  mem : x ∈ Ioo (0 : ℝ) 1
  /-- The first vertex is inside the square. -/
  mem_left : a ∈ Ioo (0 : ℝ) 1
  /-- The second vertex is inside the square. -/
  mem_right : b ∈ Ioo (0 : ℝ) 1
  /-- The first vertex. -/
  vertex_left : G.vertex p = h ⟨x, a⟩
  /-- The second vertex. -/
  vertex_right : G.vertex q = h ⟨x, b⟩
  /-- There are no further vertices. -/
  eq_or_eq : ∀ w, G.vertex w ∈ h '' unitSquare → w = p ∨ w = q
  /-- The edge between the vertices stays in the disc. -/
  edge_mem : ∀ t ∈ Icc (0 : ℝ) 1, G.edge e t ∈ h '' unitSquare
  /-- The graph lies on the line. -/
  support_subset : G.support ∩ h '' unitSquare ⊆ h '' {z ∈ unitSquare | z.re = x}

omit [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S] [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] in
/-- The two vertices in the other order. -/
theorem IsZigzag.symm {G : GraphData C S} {a b : ℝ} {p q : Fin G.numVertices} {e : Fin G.numEdges}
    (H : IsZigzag G h x a b p q e) : IsZigzag G h x b a q p e :=
  ⟨H.mem, H.mem_right, H.mem_left, H.vertex_right, H.vertex_left,
    fun w hw => (H.eq_or_eq w hw).symm, H.edge_mem, H.support_subset⟩

variable [PivotalCategoryB C] {a b : ℝ}

/-- **Two vertices on a line** have as value the composite of their colours along the edge between
them. -/
theorem IsZigzag.hasValue {G : ColouredGraph C σ U'} (hd : IsEmbeddedDisc σ U h)
    {p q : Fin G.numVertices} {e : Fin G.numEdges} (H : IsZigzag G.toGraphData h x a b p q e)
    (hab : a < b) {α β : Fin G.numEdges × Bool} {s : Bool} (hq : G.halfEdges q = [α, (e, s)])
    (hp : G.halfEdges p = [(e, !s), β]) {c m d : C × Bool} (hc : (G.colour α.1, α.2) = c)
    (hm : (G.colour e, s) = m) (hd' : (G.colour β.1, β.2) = d)
    {f : 𝟙_ C ⟶ lineObj ([c] ++ [m])} {g : 𝟙_ C ⟶ lineObj (oppositeLine [m] ++ [d])}
    (hf : HEq (G.vertexColour q) f) (hg : HEq (G.vertexColour p) g) :
    HasValue G.toGraphData h unitSquare [⟨⟨x, 1⟩, c⟩, ⟨⟨x, 0⟩, d⟩] (glueLines [c] [m] [d] f g) := by
  subst hc hm hd'
  have hx := H.mem
  have ha := H.mem_left
  have hb := H.mem_right
  have hsq : ∀ {y : ℝ}, y ∈ Icc (0 : ℝ) 1 → (⟨x, y⟩ : ℂ) ∈ unitSquare := fun hy =>
    ⟨Ioo_subset_Icc_self hx, hy⟩
  have hmid : (a + b) / 2 ∈ Ioo a b := ⟨by linarith, by linarith⟩
  have hpq : p ≠ q := fun h' => by
    have h1 := hd.injOn (hsq (Ioo_subset_Icc_self ha)) (hsq (Ioo_subset_Icc_self hb))
      (H.vertex_left.symm.trans (h' ▸ H.vertex_right))
    exact hab.ne (congrArg Complex.im h1)
  have heq : (e, s) ∈ G.halfEdges q := by simp [hq]
  have hep : (e, !s) ∈ G.halfEdges p := by simp [hp]
  have hone : ∀ {w w' : Fin G.numVertices} {ω : Fin G.numEdges × Bool}, ω ∈ G.halfEdges w →
      ω ∈ G.halfEdges w' → w = w' := fun h1 h2 =>
    G.vertex_injective ((germ_start G h1).symm.trans (germ_start G h2))
  have hcont : ∀ ω, ContinuousOn (G.germ ω) (Icc 0 1) := fun ω =>
    continuousOn_iff_continuous_domRestrict.2 (isPLPath_germ G ω).1
  have hmem : ∀ (ω : Fin G.numEdges × Bool), ∀ t ∈ Icc (0 : ℝ) 1, G.germ ω t ∈ h '' unitSquare →
      G.germ ω t ∈ h '' {z ∈ unitSquare | z.re = x} := fun ω t ht h' => by
    refine H.support_subset ⟨?_, h'⟩
    obtain ⟨i, _ | _⟩ := ω
    exacts [edge_mem_support _ i ⟨sub_nonneg.2 ht.2, sub_le_self _ ht.1⟩, edge_mem_support _ i ht]
  -- the edge between the vertices
  have harm : ∀ {r : Bool} {w w' : Fin G.numVertices} {y y' : ℝ}, (e, r) ∈ G.halfEdges w →
      (e, !r) ∈ G.halfEdges w' → w ≠ w' → G.vertex w = h ⟨x, y⟩ → G.vertex w' = h ⟨x, y'⟩ →
      y ∈ Icc (0 : ℝ) 1 → y' ∈ Icc (0 : ℝ) 1 → (a + b) / 2 ∈ uIcc y y' → (a + b) / 2 ≠ y →
      ∃ ψ : ℝ → ℝ, ψ 0 = 0 ∧ StrictMonoOn ψ (Icc 0 1) ∧ ContinuousOn ψ (Icc 0 1) ∧
        MapsTo ψ (Icc 0 1) (Icc 0 1) ∧ ∀ t ∈ Icc (0 : ℝ) 1,
          G.germ (e, r) (ψ t) = h ((1 - t : ℝ) * ⟨x, y⟩ + (t : ℝ) * ⟨x, (a + b) / 2⟩) := by
    intro r w w' y y' h1 h2 hne hw hw' hy hy' hm hmy
    refine exists_lineArm hd zero_le_one (hcont _) ?_ (fun t ht => hmem _ t ht ?_) (hsq hy)
      (hsq hy') ((germ_start G h1).trans hw) ((germ_stop G h2).trans hw') hm hmy
    · intro t ht t' ht' e'
      by_cases h3 : t ∈ Ioo (0 : ℝ) 1
      · exact ((eq_of_germ_eq G h3 ht' e').2 rfl).symm
      by_cases h4 : t' ∈ Ioo (0 : ℝ) 1
      · exact (eq_of_germ_eq G h4 ht e'.symm).2 rfl
      have h5 : G.germ (e, r) 0 ≠ G.germ (e, r) 1 := fun h5 =>
        hne (G.vertex_injective ((germ_start G h1).symm.trans (h5.trans (germ_stop G h2))))
      rcases eq_endpoints_or_mem_Ioo_of_mem_Icc ht with rfl | rfl | h3' <;>
        rcases eq_endpoints_or_mem_Ioo_of_mem_Icc ht' with rfl | rfl | h4'
      exacts [rfl, (h5 e').elim, (h4 h4').elim, (h5 e'.symm).elim, rfl, (h4 h4').elim,
        (h3 h3').elim, (h3 h3').elim, (h3 h3').elim]
    · cases r
      exacts [H.edge_mem _ ⟨sub_nonneg.2 ht.2, sub_le_self _ ht.1⟩, H.edge_mem t ht]
  have hq₁ := harm heq hep hpq.symm H.vertex_right H.vertex_left (Ioo_subset_Icc_self hb)
    (Ioo_subset_Icc_self ha) (by rw [uIcc_of_ge hab.le]; exact Ioo_subset_Icc_self hmid) hmid.2.ne
  have hp₁ := harm hep (by simpa using heq) hpq H.vertex_left H.vertex_right
    (Ioo_subset_Icc_self ha) (Ioo_subset_Icc_self hb)
    (by rw [uIcc_of_le hab.le]; exact Ioo_subset_Icc_self hmid) hmid.1.ne'
  -- the other edges miss its middle
  have hgap : ∀ {ω : Fin G.numEdges × Bool}, ω.1 ≠ e → ∀ t ∈ Icc (0 : ℝ) 1,
      G.germ ω t ≠ h ⟨x, (a + b) / 2⟩ := fun {ω} hω t ht h' => by
    obtain ⟨ψ, -, -, -, hψ, h1⟩ := hq₁
    have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
    have h2 := h1 1 h11
    simp only [sub_self, Complex.ofReal_zero, zero_mul, Complex.ofReal_one, one_mul, zero_add] at h2
    refine hω (eq_of_germ_eq G (α := (e, s)) ⟨(hψ h11).1.lt_of_ne fun h3 => ?_,
      (hψ h11).2.lt_of_ne fun h3 => ?_⟩ ht (h2.trans h'.symm)).1
    · rw [← h3, germ_start G heq, H.vertex_right] at h2
      exact hmid.2.ne' (congrArg Complex.im (hd.injOn (hsq (Ioo_subset_Icc_self hb))
        (hsq ⟨by linarith [ha.1, hb.1], by linarith [ha.2, hb.2]⟩) h2))
    · rw [h3, germ_stop G hep, H.vertex_left] at h2
      exact hmid.1.ne (congrArg Complex.im (hd.injOn (hsq (Ioo_subset_Icc_self ha))
        (hsq ⟨by linarith [ha.1, hb.1], by linarith [ha.2, hb.2]⟩) h2))
  -- the outer edges
  have hout : ∀ {w w' : Fin G.numVertices} {ω : Fin G.numEdges × Bool} {y y' : ℝ},
      ω ∈ G.halfEdges w → ω.1 ≠ e → (ω.1, !ω.2) ∉ G.halfEdges w → G.vertex w = h ⟨x, y⟩ →
      G.vertex w' = h ⟨x, y'⟩ → (∀ v, G.vertex v ∈ h '' unitSquare → v = w ∨ v = w') →
      y ∈ Ioo (0 : ℝ) 1 → y' ∈ Ioo (0 : ℝ) 1 → (y + y') / 2 = (a + b) / 2 →
      ∃ ψ : ℝ → ℝ, ψ 0 = 0 ∧ StrictMonoOn ψ (Icc 0 1) ∧ ContinuousOn ψ (Icc 0 1) ∧
        MapsTo ψ (Icc 0 1) (Icc 0 1) ∧ ∀ t ∈ Icc (0 : ℝ) 1,
          G.germ ω (ψ t) = h ((1 - t : ℝ) * ⟨x, y⟩ + (t : ℝ) * ⟨x, if y < y' then 0 else 1⟩) := by
    intro w w' ω y y' h1 hω h2 hw hw' huniq hy hy' hyy
    obtain ⟨v, hv⟩ := exists_mem_halfEdges G ω
    obtain ⟨T, hT, hl, hT1⟩ := exists_lineExit hd (hcont ω) (hmem ω) hx hy hy'
      ((germ_start G h1).trans hw) (fun h3 => by
        rw [germ_stop G hv] at h3 ⊢
        rcases huniq v h3 with rfl | rfl
        exacts [(h2 hv).elim, hw']) (hyy ▸ hgap hω)
    have hend : (if y < y' then (0 : ℝ) else 1) ∈ Icc (0 : ℝ) 1 := by
      split_ifs
      exacts [⟨le_rfl, zero_le_one⟩, ⟨zero_le_one, le_rfl⟩]
    have hsub : Icc 0 T ⊆ Ico (0 : ℝ) 1 := fun t ht => ⟨ht.1, ht.2.trans_lt hT.2⟩
    obtain ⟨ψ, h3, h4, h5, h6, h7⟩ := exists_lineArm hd hT.1.le
      ((hcont ω).mono (hsub.trans Ico_subset_Icc_self)) ((injOn_germ G ω).mono hsub) hl
      (hsq (Ioo_subset_Icc_self hy)) (hsq hend) ((germ_start G h1).trans hw) hT1 right_mem_uIcc (by
        split_ifs
        exacts [hy.1.ne, hy.2.ne'])
    exact ⟨ψ, h3, h4, h5, h6.mono_right (hsub.trans Ico_subset_Icc_self), h7⟩
  have hα : α.1 ≠ e := fun h' => by
    obtain ⟨i, r⟩ := α
    obtain rfl : i = e := h'
    have hnd := hq ▸ G.nodup_halfEdges q
    have hr : r ≠ s := by simpa using hnd
    have hr' : r = !s := by cases r <;> cases s <;> simp at hr ⊢
    exact hpq (hone hep (by simp [hq, hr']))
  have hβ : β.1 ≠ e := fun h' => by
    obtain ⟨i, r⟩ := β
    obtain rfl : i = e := h'
    have hnd := hp ▸ G.nodup_halfEdges p
    have hr : (!s) ≠ r := by simpa using hnd
    have hr' : r = s := by cases r <;> cases s <;> simp at hr ⊢
    exact hpq (hone (by simp [hp, hr']) heq)
  have hq₂ := hout (w := q) (w' := p) (ω := α) (by simp [hq]) hα (by
    simp only [hq, List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨fun h' => by simpa using congrArg Prod.snd h', fun h' => hα (congrArg Prod.fst h')⟩)
    H.vertex_right H.vertex_left (fun v hv => (H.eq_or_eq v hv).symm) hb ha (by ring)
  have hp₂ := hout (w := p) (w' := q) (ω := β) (by simp [hp]) hβ (by
    simp only [hp, List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨fun h' => hβ (congrArg Prod.fst h'), fun h' => by simpa using congrArg Prod.snd h'⟩)
    H.vertex_left H.vertex_right H.eq_or_eq ha hb rfl
  rw [if_neg hab.not_gt] at hq₂
  rw [if_pos hab] at hp₂
  -- the two halves of the square
  set c := (a + b) / 2
  have hc : c ∈ Ioo (0 : ℝ) 1 := ⟨ha.1.trans hmid.1, hmid.2.trans hb.2⟩
  have hQ₁ : interior (unitSquare ∩ {z : ℂ | c ≤ z.im}) = openUnitSquare ∩ {z | c < z.im} := by
    rw [interior_inter, interior_unitSquare, Complex.interior_setOfPred_le_im]
  have hQ₂ : interior (unitSquare ∩ {z : ℂ | z.im ≤ c}) = openUnitSquare ∩ {z | z.im < c} := by
    rw [interior_inter, interior_unitSquare, Complex.interior_setOfPred_im_le]
  have hst₁ : G.IsStar h (unitSquare ∩ {z | c ≤ z.im}) q ⟨x, b⟩ [⟨x, 1⟩, ⟨x, c⟩] := by
    refine isStar_of_line hd.injOn inter_subset_left ?_ ⟨subset_closure ?_, ?_⟩
      ⟨subset_closure ?_, ?_⟩ (fun z hz => ?_) H.vertex_right (fun w hw => ?_) H.support_subset hq
      hq₂ hq₁
    · rw [hQ₁]
      exact ⟨⟨hx, hb⟩, hmid.2⟩
    · exact ⟨hsq ⟨zero_le_one, le_rfl⟩, hc.2.le⟩
    · rw [hQ₁]
      exact fun h' => lt_irrefl _ h'.1.2.2
    · exact ⟨hsq (Ioo_subset_Icc_self hc), le_refl c⟩
    · rw [hQ₁]
      exact fun h' => lt_irrefl c h'.2
    · rw [uIcc_of_le hb.2.le, uIcc_of_ge hmid.2.le]
      exact (le_total z b).symm.imp (fun h' => ⟨h', hz.1.2.2⟩) fun h' => ⟨hz.2, h'⟩
    · obtain ⟨z, hz, e'⟩ := hw
      refine (H.eq_or_eq w ⟨z, hz.1, e'⟩).resolve_left ?_
      rintro rfl
      obtain rfl := hd.injOn hz.1 (hsq (Ioo_subset_Icc_self ha)) (e'.trans H.vertex_left)
      exact hmid.1.not_ge hz.2
  have hst₂ : G.IsStar h (unitSquare ∩ {z | z.im ≤ c}) p ⟨x, a⟩ [⟨x, c⟩, ⟨x, 0⟩] := by
    refine isStar_of_line hd.injOn inter_subset_left ?_ ⟨subset_closure ?_, ?_⟩
      ⟨subset_closure ?_, ?_⟩ (fun z hz => ?_) H.vertex_left (fun w hw => ?_) H.support_subset hp
      hp₁ hp₂
    · rw [hQ₂]
      exact ⟨⟨hx, ha⟩, hmid.1⟩
    · exact ⟨hsq (Ioo_subset_Icc_self hc), le_refl c⟩
    · rw [hQ₂]
      exact fun h' => lt_irrefl c h'.2
    · exact ⟨hsq ⟨le_rfl, zero_le_one⟩, hc.1.le⟩
    · rw [hQ₂]
      exact fun h' => lt_irrefl _ h'.1.2.1
    · rw [uIcc_of_le hmid.1.le, uIcc_of_ge ha.1.le]
      exact (le_total a z).imp (fun h' => ⟨h', hz.2⟩) fun h' => ⟨hz.1.2.1, h'⟩
    · obtain ⟨z, hz, e'⟩ := hw
      refine (H.eq_or_eq w ⟨z, hz.1, e'⟩).resolve_right ?_
      rintro rfl
      obtain rfl := hd.injOn hz.1 (hsq (Ioo_subset_Icc_self hb)) (e'.trans H.vertex_right)
      exact hmid.2.not_ge hz.2
  -- the values of the halves
  have hup : {z : ℂ | (conj (-Complex.I) * z).re ≤ -c} = {z | c ≤ z.im} := by ext z; simp
  have hdown : {z : ℂ | -c ≤ (conj (-Complex.I) * z).re} = {z | z.im ≤ c} := by ext z; simp
  have v₁ := HasValue.vertex (G := G.toGraphData) (h := h) (Q := unitSquare ∩ {z | c ≤ z.im})
    (L := [⟨⟨x, 1⟩, (G.colour α.1, α.2)⟩, ⟨⟨x, c⟩, (G.colour e, s)⟩]) q ⟨x, b⟩
    (by simp [GraphData.ends, hq]) hst₁
  have v₂ := HasValue.vertex (G := G.toGraphData) (h := h) (Q := unitSquare ∩ {z | z.im ≤ c})
    (L := [⟨⟨x, c⟩, opposite (G.colour e, s)⟩, ⟨⟨x, 0⟩, (G.colour β.1, β.2)⟩]) p ⟨x, a⟩
    (by simp [GraphData.ends, hp]) hst₂
  rw [← hup] at v₁
  rw [← hdown] at v₂
  have hfr : ∀ {z : ℂ}, z ∈ unitSquare → z ∉ openUnitSquare → z ∈ frontier unitSquare :=
    fun hz hn => ⟨subset_closure hz, by rwa [interior_unitSquare]⟩
  have hcut := HasValue.cut (U := [⟨⟨x, 1⟩, (G.colour α.1, α.2)⟩])
    (X := [⟨⟨x, c⟩, (G.colour e, s)⟩]) (W := [⟨⟨x, 0⟩, (G.colour β.1, β.2)⟩]) (-Complex.I) (-c)
    rfl rfl (neg_ne_zero.2 Complex.I_ne_zero) (fun y hy => ?_) (fun y hy => ?_)
    (List.pairwise_singleton _ _) ⟨⟨x, c⟩, ?_, ⟨1, c⟩, hfr ?_ ?_, ⟨0, c⟩, hfr ?_ ?_, by simp,
      by simp, by simp, ?_⟩ v₁ v₂
  · refine (congrArg (HasValue G.toGraphData h unitSquare _)
      ((Category.comp_id _).trans ?_)).mp hcut
    exact congrArg₂ (glueLines _ _ _)
      (eq_of_heq ((comp_castLine_heq _ _).trans ((comp_castLine_heq _ _).trans hf)))
      (eq_of_heq ((comp_castLine_heq _ _).trans ((comp_castLine_heq _ _).trans hg)))
  · rw [List.mem_singleton.1 hy, interior_unitSquare]
    exact ⟨⟨hx, hc⟩, by simp⟩
  · rcases List.mem_append.1 hy with hy | hy <;> rw [List.mem_singleton.1 hy]
    · simpa using hc.2.ne'
    · simpa using hc.1.ne'
  · rw [interior_unitSquare]
    exact ⟨hx, hc⟩
  · exact ⟨⟨zero_le_one, le_rfl⟩, Ioo_subset_Icc_self hc⟩
  · exact fun h' => lt_irrefl _ h'.1.2
  · exact ⟨⟨le_rfl, zero_le_one⟩, Ioo_subset_Icc_self hc⟩
  · exact fun h' => lt_irrefl _ h'.1.1
  · exact pairwise_arg_cut hx hc

/-- **Two turns upwards.** The edge `d` with the colour `Xᘁ` comes from below and ends at `p`, the
edge `e` with the colour `X` runs down from `q` to `p`, and the edge `d'` with the colour `Xᘁ`
leaves `q` upwards. The value is that of one strand with the colour `Xᘁ` that runs upwards. -/
theorem IsZigzag.hasValue_up {G : ColouredGraph C σ U'} (hd : IsEmbeddedDisc σ U h)
    {p q : Fin G.numVertices} {e d d' : Fin G.numEdges}
    (H : IsZigzag G.toGraphData h x a b p q e) (hab : a < b) {X : C}
    (he : G.colour e = X) (hd₁ : G.colour d = (Xᘁ : C)) (hd₂ : G.colour d' = (Xᘁ : C))
    (hp : G.halfEdges p = [(e, false), (d, false)])
    (hp' : HEq (G.vertexColour p) (turnOn ((Xᘁ : C), true)))
    (hq : G.halfEdges q = [(d', true), (e, true)])
    (hq' : HEq (G.vertexColour q) (turnOn (X, false))) :
    HasValue G.toGraphData h unitSquare
      [⟨⟨x, 1⟩, ((Xᘁ : C), true)⟩, ⟨⟨x, 0⟩, ((Xᘁ : C), false)⟩] (turnOn ((Xᘁ : C), true)) := by
  have key := H.hasValue hd hab hq hp (c := ((Xᘁ : C), true)) (m := (X, true))
    (d := ((Xᘁ : C), false)) (by rw [hd₂]) (by rw [he]) (by rw [hd₁]) (f := turnOn (X, false))
    (g := turnOn ((Xᘁ : C), true)) hq' hp'
  rwa [glueLines_turnOn_dual] at key

/-- **Two turns downwards.** The edge `d` with the colour `X` comes from above and ends at `p`, the
edge `e` with the colour `Xᘁ` runs up from `q` to `p`, and the edge `d'` with the colour `X` leaves
`q` downwards. The value is that of one strand with the colour `X` that runs downwards. -/
theorem IsZigzag.hasValue_down {G : ColouredGraph C σ U'} (hd : IsEmbeddedDisc σ U h)
    {p q : Fin G.numVertices} {e d d' : Fin G.numEdges}
    (H : IsZigzag G.toGraphData h x a b p q e) (hba : b < a) {X : C}
    (he : G.colour e = (Xᘁ : C)) (hd₁ : G.colour d = X) (hd₂ : G.colour d' = X)
    (hp : G.halfEdges p = [(d, false), (e, false)])
    (hp' : HEq (G.vertexColour p) (turnOn ((Xᘁ : C), true)))
    (hq : G.halfEdges q = [(e, true), (d', true)])
    (hq' : HEq (G.vertexColour q) (turnOn (X, false))) :
    HasValue G.toGraphData h unitSquare
      [⟨⟨x, 0⟩, (X, true)⟩, ⟨⟨x, 1⟩, (X, false)⟩] (turnOn (X, true)) := by
  have key := H.symm.hasValue hd hba hp hq (c := (X, false)) (m := ((Xᘁ : C), false))
    (d := (X, true)) (by rw [hd₁]) (by rw [he]) (by rw [hd₂]) (f := turnOn ((Xᘁ : C), true))
    (g := turnOn (X, false)) hp' hq'
  rw [glueLines_dual_turnOn] at key
  exact (congrArg (HasValue G.toGraphData h unitSquare _) ((Category.comp_id _).trans
    (rotateLine_turnOn X))).mp key.rotate

end Graph

end RefinedNotions.StringNet
