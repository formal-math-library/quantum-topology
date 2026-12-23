import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.LabellingOps
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.LevelTopology
import Canon.Other.Proofs.Lemmas.Topology.EdgeLoop
import Mathlib.Analysis.Convex.Contractible

/-!
# The labels on the two sides of a labelled surface

Near each of its points a two-sided surface cuts a small ball into two halves, on each of which a
labelling of the complement is constant along paths. When, at some point of each component, the
two labels are the ends of the edge that labels the surface, they are so at every point.

## Main results

* `Canon.IsSmoothTwoSidedSurface.exists_isSurfaceHalves`: small balls with two halves.
* `Canon.IsSmoothTwoSidedSurface.halvesMatch_of_seed`: the two ends on the two halves.
-/

noncomputable section

open Set Metric Topology
open scoped Manifold ContDiff

namespace Canon

variable {M : Type*} [TopologicalSpace M]

/-- An open set, in which paths with common ends are homotopic, cut by `S` into two path connected
halves, both adherent to every point of `S` in it. -/
structure IsSurfaceHalves (S O A B : Set M) : Prop where
  isOpen : IsOpen O
  isOpen_left : IsOpen A
  isOpen_right : IsOpen B
  isPathConnected : IsPathConnected O
  isPathConnected_inter : IsPathConnected (S ∩ O)
  isPathConnected_left : IsPathConnected A
  isPathConnected_right : IsPathConnected B
  disjoint : Disjoint A B
  diff_eq : O \ S = A ∪ B
  subset_closure : S ∩ O ⊆ closure A ∩ closure B
  homotopic : ∀ (a b : M) (η η' : Path a b),
    (∀ t, η t ∈ O) → (∀ t, η' t ∈ O) → η.Homotopic η'

variable [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] {S : Set M}

/-- Inside every open set around a point of a smooth two-sided surface is a ball that the surface
cuts into two halves. -/
theorem IsSmoothTwoSidedSurface.exists_isSurfaceHalves (hS : IsSmoothTwoSidedSurface S) {x : M}
    (hx : x ∈ S) {U : Set M} (hU : IsOpen U) (hxU : x ∈ U) :
    ∃ O A B, x ∈ O ∧ O ⊆ U ∧ IsSurfaceHalves S O A B := by
  obtain ⟨e₀, -, hxe, he₀⟩ := hS.exists_chart hx
  set e := e₀.restrOpen U hU
  have hxe' : x ∈ e.source := ⟨hxe, hxU⟩
  have hz : ∀ y ∈ e.source, y ∈ S ↔ (e y).val 2 = 0 := fun y hy => he₀ y hy.1
  obtain ⟨W, hW, hWt⟩ := isOpen_induced_iff.1 e.open_target
  have hxW : (e x).val ∈ W := (Set.ext_iff.1 hWt (e x)).2 (e.map_source hxe')
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (hW.mem_nhds hxW)
  set q₀ : (EuclideanSpace ℝ (Fin 3)) := (e x).val
  set K : Set (EuclideanSpace ℝ (Fin 3)) := ball q₀ r ∩ {q | 0 ≤ q 0} with hK
  have hKconv : Convex ℝ K :=
    (convex_ball _ _).inter (convex_halfSpace_ge (IsLinearMap.mk (by simp) (by simp)) 0)
  have htgt : ∀ q (hq : q ∈ K), (⟨q, hq.2⟩ : EuclideanHalfSpace 3) ∈ e.target := fun q hq =>
    (Set.ext_iff.1 hWt ⟨q, hq.2⟩).1 (hball hq.1)
  let j : K → M := fun q => e.symm ⟨q.1, q.2.2⟩
  have hj : Continuous j :=
    e.continuousOn_symm.comp_continuous (continuous_subtype_val.subtype_mk _) fun q => htgt _ q.2
  have hje : ∀ q : K, j q ∈ e.source ∧ (e (j q)).val = q.1 := fun q =>
    ⟨e.map_target (htgt _ q.2), congrArg Subtype.val (e.right_inv (htgt _ q.2))⟩
  set O := e.source ∩ e ⁻¹' (Subtype.val ⁻¹' ball q₀ r) with hO
  have hO' : ∀ y ∈ O, (e y).val ∈ K := fun y hy => ⟨hy.2, (e y).2⟩
  have hOj : ∀ y (hy : y ∈ O), j ⟨(e y).val, hO' y hy⟩ = y := fun y hy => e.left_inv hy.1
  have hjO : ∀ q : K, j q ∈ O := fun q => ⟨(hje q).1, by
    show (e (j q)).val ∈ ball q₀ r
    rw [(hje q).2]
    exact q.2.1⟩
  have hopen : ∀ C : Set (EuclideanSpace ℝ (Fin 3)), IsOpen C →
      IsOpen (O ∩ (fun y => (e y).val) ⁻¹' C) := fun C hC => by
    have : O ∩ (fun y => (e y).val) ⁻¹' C =
        e.source ∩ e ⁻¹' (Subtype.val ⁻¹' (ball q₀ r ∩ C)) := by
      ext y; simp [hO, and_assoc]
    rw [this]
    exact e.isOpen_inter_preimage ((isOpen_ball.inter hC).preimage continuous_subtype_val)
  -- a convex part of the model gives a path connected part of the ball
  have hpc : ∀ C : Set (EuclideanSpace ℝ (Fin 3)), Convex ℝ C → (K ∩ C).Nonempty →
      IsPathConnected (O ∩ (fun y => (e y).val) ⁻¹' C) := fun C hC hne => by
    have h1 := (hKconv.inter hC).isPathConnected hne
    rw [show O ∩ (fun y => (e y).val) ⁻¹' C = j '' (Subtype.val ⁻¹' C) from ?_]
    · refine IsPathConnected.image' ?_ hj.continuousOn
      rwa [IsInducing.subtypeVal.isPathConnected_iff, Subtype.image_preimage_coe]
    · ext y
      refine ⟨fun hy => ⟨⟨_, hO' y hy.1⟩, hy.2, hOj y hy.1⟩, ?_⟩
      rintro ⟨q, hq, rfl⟩
      exact ⟨hjO q, show (e (j q)).val ∈ C by rw [(hje q).2]; exact hq⟩
  have hxO : x ∈ O := ⟨hxe', mem_ball_self hr⟩
  have hq₀ : q₀ 2 = 0 := (hz x hxe').1 hx
  have hlin : IsLinearMap ℝ fun q : EuclideanSpace ℝ (Fin 3) => q 2 :=
    IsLinearMap.mk (by simp) (by simp)
  -- every point of the surface in the ball is approached from both halves
  have hclose : ∀ (s : ℝ), s ≠ 0 → ∀ y ∈ S ∩ O,
      y ∈ closure (O ∩ (fun y => (e y).val) ⁻¹' {q | 0 < s * q 2}) := by
    intro s hs y ⟨hyS, hyO⟩
    rw [_root_.mem_closure_iff]
    intro N hN hyN
    have hy2 : (e y).val 2 = 0 := (hz y hyO.1).1 hyS
    obtain ⟨N', hN', hNN⟩ := isOpen_induced_iff.1 (hN.preimage hj)
    have hyN' : (e y).val ∈ N' := (Set.ext_iff.1 hNN ⟨(e y).val, hO' y hyO⟩).2
      (show j ⟨_, hO' y hyO⟩ ∈ N by rw [hOj y hyO]; exact hyN)
    have hcont : ContinuousAt (fun t : ℝ => (e y).val + (t * s) • EuclideanSpace.single 2 (1 : ℝ))
        0 := by fun_prop
    obtain ⟨ε, hε, hεN⟩ := Metric.mem_nhds_iff.1
      (hcont.preimage_mem_nhds ((hN'.inter isOpen_ball).mem_nhds
        (show _ ∈ N' ∩ ball q₀ r by simp; exact ⟨hyN', (hO' y hyO).1⟩)))
    obtain ⟨hqN, hqb⟩ := hεN (show ε / 2 ∈ ball (0 : ℝ) ε by
      rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_of_pos (half_pos hε)]; linarith)
    have hqK : (e y).val + (ε / 2 * s) • EuclideanSpace.single 2 (1 : ℝ) ∈ K :=
      ⟨hqb, by simpa using (e y).2⟩
    refine ⟨j ⟨_, hqK⟩, (Set.ext_iff.1 hNN ⟨_, hqK⟩).1 hqN, hjO _, ?_⟩
    show 0 < s * (e (j ⟨_, hqK⟩)).val 2
    rw [(hje _).2]
    have : 0 < ε / 2 * (s * s) := mul_pos (half_pos hε) (mul_self_pos.2 hs)
    simpa [hy2, mul_assoc, mul_comm, mul_left_comm] using this
  have hne : ∀ s : ℝ, s ≠ 0 → (K ∩ {q | 0 < s * q 2}).Nonempty := fun s hs => by
    obtain ⟨y, -, hy⟩ := mem_closure_iff_nhds.1 (hclose s hs x ⟨hx, hxO⟩) univ Filter.univ_mem
    exact ⟨_, hO' y hy.1, hy.2⟩
  refine ⟨O, O ∩ (fun y => (e y).val) ⁻¹' {q | 0 < (1 : ℝ) * q 2},
    O ∩ (fun y => (e y).val) ⁻¹' {q | 0 < (-1 : ℝ) * q 2}, hxO, fun y hy => hy.1.2,
    { isOpen := by simpa using hopen univ isOpen_univ
      isOpen_left := hopen _ (isOpen_lt continuous_const (by fun_prop))
      isOpen_right := hopen _ (isOpen_lt continuous_const (by fun_prop))
      isPathConnected := by simpa using hpc univ convex_univ ⟨q₀, hO' x hxO, mem_univ _⟩
      isPathConnected_inter := ?_
      isPathConnected_left := hpc _ (by simpa using convex_halfSpace_gt hlin 0) (hne 1 one_ne_zero)
      isPathConnected_right := hpc _ (by simpa using convex_halfSpace_lt hlin 0)
        (hne (-1) (by norm_num))
      disjoint := ?_
      diff_eq := ?_
      subset_closure := fun y hy => ⟨hclose 1 one_ne_zero y hy, hclose (-1) (by norm_num) y hy⟩
      homotopic := ?_ }⟩
  · rw [show S ∩ O = O ∩ (fun y => (e y).val) ⁻¹' {q | q 2 = 0} from ?_]
    · exact hpc _ (convex_hyperplane hlin 0) ⟨q₀, hO' x hxO, hq₀⟩
    · ext y
      exact ⟨fun hy => ⟨hy.2, (hz y hy.2.1).1 hy.1⟩, fun hy => ⟨(hz y hy.1.1).2 hy.2, hy.1⟩⟩
  · refine disjoint_left.2 fun y hy hy' => ?_
    have h1 : 0 < (e y).val 2 := by simpa using hy.2
    have h2 : (e y).val 2 < 0 := by simpa using hy'.2
    linarith
  · ext y
    simp only [mem_sdiff, mem_union, mem_inter_iff, mem_preimage, mem_ofPred_eq, one_mul,
      neg_mul, neg_pos]
    constructor
    · rintro ⟨hyO, hyS⟩
      exact (lt_or_gt_of_ne fun h => hyS ((hz y hyO.1).2 h)).symm.imp (⟨hyO, ·⟩) (⟨hyO, ·⟩)
    · rintro (⟨hyO, h⟩ | ⟨hyO, h⟩) <;>
        exact ⟨hyO, fun hyS => by linarith [(hz y hyO.1).1 hyS]⟩
  · intro a b η η' hη hη'
    have : ContractibleSpace K := hKconv.contractibleSpace ⟨_, hO' x hxO⟩
    let φ : K ≃ₜ O :=
      { toFun := fun q => ⟨j q, hjO q⟩
        invFun := fun y => ⟨(e y).val, hO' y y.2⟩
        left_inv := fun q => Subtype.ext (hje q).2
        right_inv := fun y => Subtype.ext (hOj y y.2)
        continuous_toFun := hj.subtype_mk _
        continuous_invFun := (continuous_subtype_val.comp (e.continuousOn.comp_continuous
          continuous_subtype_val fun y => y.2.1)).subtype_mk _ }
    have hs : IsSimplyConnected O := φ.toHomotopyEquiv.simplyConnectedSpace_iff.1 inferInstance
    exact hs.path_homotopic (range_subset_iff.2 hη) (range_subset_iff.2 hη')

variable {x₀ : M} {V : Type*} {actV : FundamentalGroup M x₀ → V → V}
  {actE : FundamentalGroup M x₀ → V × V → V × V} (Lc : Labelling actV Sᶜ) (Ls : Labelling actE S)

/-- The labels read from `x` on the two halves are, up to their order, the edge at `x`. -/
def HalvesMatch (O A B : Set M) (x : M) (hx : x ∈ S) : Prop :=
  ∀ (p : Path.Homotopic.Quotient x₀ x) (a b : M) (ha : a ∈ Sᶜ) (hb : b ∈ Sᶜ), a ∈ A → b ∈ B →
    ∀ (η : Path x a) (η' : Path x b), (∀ t, η t ∈ O) → (∀ t, η' t ∈ O) →
      Ls.toFun x hx p = (Lc.toFun a ha (p.trans (.mk η)), Lc.toFun b hb (p.trans (.mk η'))) ∨
        Ls.toFun x hx p = (Lc.toFun b hb (p.trans (.mk η')), Lc.toFun a ha (p.trans (.mk η)))

variable {Lc Ls}

omit [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] in
/-- Matching at one point of the surface in a ball gives matching at all of them. -/
theorem HalvesMatch.trans_point {O A B : Set M} (h : IsSurfaceHalves S O A B) {x y : M}
    (hx : x ∈ S) (hy : y ∈ S) (hxO : x ∈ O) (hyO : y ∈ O)
    (hm : HalvesMatch Lc Ls O A B x hx) : HalvesMatch Lc Ls O A B y hy := by
  intro p a b ha hb haA hbB η η' hη hη'
  obtain ⟨ζ, hζ⟩ := h.isPathConnected_inter.joinedIn y ⟨hy, hyO⟩ x ⟨hx, hxO⟩
  obtain ⟨θ, hθ⟩ := h.isPathConnected.joinedIn x hxO a (η.target ▸ hη 1)
  obtain ⟨θ', hθ'⟩ := h.isPathConnected.joinedIn x hxO b (η'.target ▸ hη' 1)
  have hjoin : ∀ {c : M} (μ : Path y c) (ν : Path x c), (∀ t, μ t ∈ O) → (∀ t, ν t ∈ O) →
      (p.trans (.mk ζ)).trans (.mk ν) = p.trans (.mk μ) := fun μ ν hμ hν => by
    rw [Path.Homotopic.Quotient.trans_assoc, ← Path.Homotopic.Quotient.mk_trans]
    congr 1
    refine Path.Homotopic.Quotient.eq.mpr (h.homotopic _ _ _ _ (fun t => ?_) hμ)
    rcases Path.trans_range ζ ν ▸ mem_range_self t with ⟨s, hs⟩ | ⟨s, hs⟩
    exacts [hs ▸ (hζ s).2, hs ▸ hν s]
  have := hm (p.trans (.mk ζ)) a b ha hb haA hbB θ θ' hθ hθ'
  rwa [hjoin η θ hη hθ, hjoin η' θ' hη' hθ',
    Ls.map_path y x hy hx p ζ fun t => (hζ t).1] at this

omit [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] in
/-- The labels along a half are constant, so a smaller ball matches exactly when a larger does. -/
theorem HalvesMatch.iff_of_subset {O A B O' A' B' : Set M} (h : IsSurfaceHalves S O A B)
    (h' : IsSurfaceHalves S O' A' B') (hsub : O' ⊆ O) {x : M} (hx : x ∈ S) (hxO : x ∈ O') :
    HalvesMatch Lc Ls O' A' B' x hx ↔ HalvesMatch Lc Ls O A B x hx := by
  have hAS : ∀ {O A B : Set M}, IsSurfaceHalves S O A B → A ⊆ O ∩ Sᶜ ∧ B ⊆ O ∩ Sᶜ := fun h =>
    ⟨fun y hy => h.diff_eq.ge (Or.inl hy), fun y hy => h.diff_eq.ge (Or.inr hy)⟩
  have hA' : A' ⊆ A ∪ B := fun y hy => h.diff_eq.le ⟨hsub ((hAS h').1 hy).1, ((hAS h').1 hy).2⟩
  have hB' : B' ⊆ A ∪ B := fun y hy => h.diff_eq.le ⟨hsub ((hAS h').2 hy).1, ((hAS h').2 hy).2⟩
  have hside := fun C (hC : IsPathConnected C) (hCs : C ⊆ A ∪ B) =>
    hC.isConnected.isPreconnected.subset_or_subset h.isOpen_left h.isOpen_right h.disjoint hCs
  -- the two small halves lie in different large ones
  have hmeet : (∃ y ∈ A', y ∈ A) ∨ ∃ y ∈ B', y ∈ A := by
    obtain ⟨y, hyO, hyA⟩ :=
      _root_.mem_closure_iff.1 (h.subset_closure ⟨hx, hsub hxO⟩).1 O' h'.isOpen hxO
    exact (h'.diff_eq.le ⟨hyO, ((hAS h).1 hyA).2⟩).imp (⟨y, ·, hyA⟩) (⟨y, ·, hyA⟩)
  have hmeet' : (∃ y ∈ A', y ∈ B) ∨ ∃ y ∈ B', y ∈ B := by
    obtain ⟨y, hyO, hyB⟩ :=
      _root_.mem_closure_iff.1 (h.subset_closure ⟨hx, hsub hxO⟩).2 O' h'.isOpen hxO
    exact (h'.diff_eq.le ⟨hyO, ((hAS h).2 hyB).2⟩).imp (⟨y, ·, hyB⟩) (⟨y, ·, hyB⟩)
  -- labels are constant on each half
  have hconst : ∀ {C : Set M}, IsPathConnected C → C ⊆ O ∩ Sᶜ →
      ∀ (p : Path.Homotopic.Quotient x₀ x) (a c : M) (ha : a ∈ Sᶜ) (hc : c ∈ Sᶜ), a ∈ C → c ∈ C →
      ∀ (η : Path x a) (θ : Path x c), (∀ t, η t ∈ O) → (∀ t, θ t ∈ O) →
        Lc.toFun a ha (p.trans (.mk η)) = Lc.toFun c hc (p.trans (.mk θ)) := by
    intro C hC hCS p a c ha hc haC hcC η θ hη hθ
    obtain ⟨ζ, hζ⟩ := hC.joinedIn a haC c hcC
    rw [← Lc.map_path a c ha hc (p.trans (.mk η)) ζ fun t => (hCS (hζ t)).2,
      Path.Homotopic.Quotient.trans_assoc, ← Path.Homotopic.Quotient.mk_trans]
    congr 2
    refine Path.Homotopic.Quotient.eq.mpr (h.homotopic _ _ _ _ (fun t => ?_) hθ)
    rcases Path.trans_range η ζ ▸ mem_range_self t with ⟨s, hs⟩ | ⟨s, hs⟩
    exacts [hs ▸ hη s, hs ▸ (hCS (hζ s)).1]
  obtain ⟨a₀, haA'⟩ := h'.isPathConnected_left.nonempty
  obtain ⟨b₀, hbB'⟩ := h'.isPathConnected_right.nonempty
  obtain ⟨η₀, hη₀⟩ := h'.isPathConnected.joinedIn x hxO a₀ ((hAS h').1 haA').1
  obtain ⟨η₀', hη₀'⟩ := h'.isPathConnected.joinedIn x hxO b₀ ((hAS h').2 hbB').1
  have key : ∀ {C : Set M}, IsPathConnected C → C ⊆ O ∩ Sᶜ → ∀ {C' : Set M}, C' ⊆ C →
      ∀ {a₁ : M} (ha₁ : a₁ ∈ Sᶜ), a₁ ∈ C' → ∀ (η₁ : Path x a₁), (∀ t, η₁ t ∈ O') →
      ∀ (p : Path.Homotopic.Quotient x₀ x) (a : M) (ha : a ∈ Sᶜ), a ∈ C →
      ∀ (η : Path x a), (∀ t, η t ∈ O) →
        Lc.toFun a ha (p.trans (.mk η)) = Lc.toFun a₁ ha₁ (p.trans (.mk η₁)) :=
    fun hC hCS _ hsubC _ ha₁ ha₁C η₁ hη₁ p a ha haC η hη =>
      hconst hC hCS p a _ ha ha₁ haC (hsubC ha₁C) η η₁ hη fun t => hsub (hη₁ t)
  rcases hside A' h'.isPathConnected_left hA' with hAA | hAB <;>
    rcases hside B' h'.isPathConnected_right hB' with hBA | hBB
  · rcases hmeet' with ⟨y, hy, hy'⟩ | ⟨y, hy, hy'⟩
    exacts [absurd hy' (disjoint_left.1 h.disjoint (hAA hy)),
      absurd hy' (disjoint_left.1 h.disjoint (hBA hy))]
  · constructor
    · intro hm p a b ha hb haA hbB η η' hη hη'
      rw [key h.isPathConnected_left (hAS h).1 hAA ((hAS h').1 haA').2 haA' η₀ hη₀ p a ha haA η hη,
        key h.isPathConnected_right (hAS h).2 hBB ((hAS h').2 hbB').2 hbB' η₀' hη₀' p b hb hbB η'
          hη']
      exact hm p a₀ b₀ _ _ haA' hbB' η₀ η₀' hη₀ hη₀'
    · intro hm p a b ha hb haA hbB η η' hη hη'
      exact hm p a b ha hb (hAA haA) (hBB hbB) η η' (fun t => hsub (hη t)) fun t => hsub (hη' t)
  · constructor
    · intro hm p a b ha hb haA hbB η η' hη hη'
      rw [key h.isPathConnected_left (hAS h).1 hBA ((hAS h').2 hbB').2 hbB' η₀' hη₀' p a ha haA η
          hη,
        key h.isPathConnected_right (hAS h).2 hAB ((hAS h').1 haA').2 haA' η₀ hη₀ p b hb hbB η'
          hη']
      exact (hm p a₀ b₀ _ _ haA' hbB' η₀ η₀' hη₀ hη₀').symm
    · intro hm p a b ha hb haA hbB η η' hη hη'
      exact (hm p b a hb ha (hBA hbB) (hAB haA) η' η (fun t => hsub (hη' t))
        fun t => hsub (hη t)).symm
  · rcases hmeet with ⟨y, hy, hy'⟩ | ⟨y, hy, hy'⟩
    exacts [absurd (hAB hy) (disjoint_left.1 h.disjoint hy'),
      absurd (hBB hy) (disjoint_left.1 h.disjoint hy')]

/-- When near some point of the component of `x` there occur points labelled by the two different
ends of the edge there, the two halves of any ball at `x` carry the two ends. -/
theorem IsSmoothTwoSidedSurface.halvesMatch_of_seed (hS : IsSmoothTwoSidedSurface S) {x : M}
    (hx : x ∈ S) {O A B : Set M} (h : IsSurfaceHalves S O A B) (hxO : x ∈ O) {y : M}
    (hyC : y ∈ connectedComponentIn S x)
    (hseedy : ∀ (hy : y ∈ S) (p : Path.Homotopic.Quotient x₀ y),
      (Ls.toFun y hy p).1 ≠ (Ls.toFun y hy p).2 ∧ ∀ O : Set M, IsOpen O → y ∈ O →
        ∃ (a b : M) (ha : a ∈ Sᶜ) (hb : b ∈ Sᶜ) (η : Path y a) (η' : Path y b),
          (∀ t, η t ∈ O) ∧ (∀ t, η' t ∈ O) ∧
          Lc.toFun a ha (p.trans (.mk η)) = (Ls.toFun y hy p).1 ∧
          Lc.toFun b hb (p.trans (.mk η')) = (Ls.toFun y hy p).2) :
    HalvesMatch Lc Ls O A B x hx := by
  classical
  -- any two balls at a point match together
  have hiff : ∀ {y : M} (hy : y ∈ S) {O A B O' A' B' : Set M}, IsSurfaceHalves S O A B →
      IsSurfaceHalves S O' A' B' → y ∈ O → y ∈ O' →
      (HalvesMatch Lc Ls O A B y hy ↔ HalvesMatch Lc Ls O' A' B' y hy) := by
    intro y hy O A B O' A' B' h h' hyO hyO'
    obtain ⟨O₂, A₂, B₂, hy₂, hsub, h₂⟩ :=
      hS.exists_isSurfaceHalves hy (h.isOpen.inter h'.isOpen) ⟨hyO, hyO'⟩
    exact (HalvesMatch.iff_of_subset h h₂ (hsub.trans inter_subset_left) hy hy₂).symm.trans
      (HalvesMatch.iff_of_subset h' h₂ (hsub.trans inter_subset_right) hy hy₂)
  choose O₀ A₀ B₀ hO₀ _ h₀ using fun y : S =>
    hS.exists_isSurfaceHalves y.2 isOpen_univ (mem_univ (y : M))
  let G : S → Prop := fun y => HalvesMatch Lc Ls (O₀ y) (A₀ y) (B₀ y) y y.2
  have hloc : ∀ y z : S, (z : M) ∈ O₀ y → (G z ↔ G y) := fun y z hz =>
    (hiff z.2 (h₀ z) (h₀ y) (hO₀ z) hz).trans
      ⟨HalvesMatch.trans_point (h₀ y) z.2 y.2 hz (hO₀ y),
        HalvesMatch.trans_point (h₀ y) y.2 z.2 (hO₀ y) hz⟩
  have hconst : IsLocallyConstant G := (IsLocallyConstant.iff_eventually_eq G).2 fun y =>
    Filter.mem_of_superset (((h₀ y).isOpen.preimage continuous_subtype_val).mem_nhds (hO₀ y))
      fun z hz => propext (hloc y z hz)
  have hy : y ∈ S := connectedComponentIn_subset S x hyC
  have hyx : (⟨y, hy⟩ : S) ∈ connectedComponent (⟨x, hx⟩ : S) := by
    rw [connectedComponentIn_eq_image hx] at hyC
    obtain ⟨z, hz, hzy⟩ := hyC
    rwa [show (⟨y, hy⟩ : S) = z from Subtype.ext hzy.symm]
  suffices hG : G ⟨y, hy⟩ by
    have hGx : G ⟨x, hx⟩ := by
      rwa [hconst.apply_eq_of_isPreconnected isPreconnected_connectedComponent
        mem_connectedComponent hyx]
    exact (hiff hx h (h₀ ⟨x, hx⟩) hxO (hO₀ _)).2 hGx
  intro p a b ha hb haA hbB η η' hη hη'
  obtain ⟨hne, hO⟩ := hseedy hy p
  obtain ⟨a₁, b₁, ha₁, hb₁, θ, θ', hθ, hθ', hl₁, hl₂⟩ :=
    hO (O₀ ⟨y, hy⟩) (h₀ _).isOpen (hO₀ ⟨y, hy⟩)
  have hd := (h₀ (⟨y, hy⟩ : S))
  have hconst' : ∀ {C : Set M}, IsPathConnected C → C ⊆ O₀ ⟨y, hy⟩ \ S →
      ∀ (c d : M) (hc : c ∈ Sᶜ) (hd' : d ∈ Sᶜ), c ∈ C → d ∈ C →
      ∀ (μ : Path y c) (ν : Path y d), (∀ t, μ t ∈ O₀ ⟨y, hy⟩) → (∀ t, ν t ∈ O₀ ⟨y, hy⟩) →
        Lc.toFun c hc (p.trans (.mk μ)) = Lc.toFun d hd' (p.trans (.mk ν)) := by
    intro C hC hCS c d hc hd' hcC hdC μ ν hμ hν
    obtain ⟨ζ, hζ⟩ := hC.joinedIn c hcC d hdC
    rw [← Lc.map_path c d hc hd' (p.trans (.mk μ)) ζ fun t => (hCS (hζ t)).2,
      Path.Homotopic.Quotient.trans_assoc, ← Path.Homotopic.Quotient.mk_trans]
    congr 2
    refine Path.Homotopic.Quotient.eq.mpr (hd.homotopic _ _ _ _ (fun t => ?_) hν)
    rcases Path.trans_range μ ζ ▸ mem_range_self t with ⟨s, hs⟩ | ⟨s, hs⟩
    exacts [hs ▸ hμ s, hs ▸ (hCS (hζ s)).1]
  have hA : A₀ ⟨y, hy⟩ ⊆ O₀ ⟨y, hy⟩ \ S := fun z hz => hd.diff_eq.ge (Or.inl hz)
  have hB : B₀ ⟨y, hy⟩ ⊆ O₀ ⟨y, hy⟩ \ S := fun z hz => hd.diff_eq.ge (Or.inr hz)
  have e := hconst' hd.isPathConnected_left hA
  have e' := hconst' hd.isPathConnected_right hB
  rcases hd.diff_eq.le ⟨(θ.target ▸ hθ 1 : a₁ ∈ _), ha₁⟩ with h1 | h1 <;>
    rcases hd.diff_eq.le ⟨(θ'.target ▸ hθ' 1 : b₁ ∈ _), hb₁⟩ with h2 | h2
  · exact absurd (hl₁.symm.trans ((e a₁ b₁ ha₁ hb₁ h1 h2 θ θ' hθ hθ').trans hl₂)) hne
  · exact Or.inl (Prod.ext (hl₁.symm.trans (e a₁ a ha₁ ha h1 haA θ η hθ hη))
      (hl₂.symm.trans (e' b₁ b hb₁ hb h2 hbB θ' η' hθ' hη')))
  · exact Or.inr (Prod.ext (hl₁.symm.trans (e' a₁ b ha₁ hb h1 hbB θ η' hθ hη'))
      (hl₂.symm.trans (e b₁ a hb₁ ha h2 haA θ' η hθ' hη)))
  · exact absurd (hl₁.symm.trans ((e' a₁ b₁ ha₁ hb₁ h1 h2 θ θ' hθ hθ').trans hl₂)) hne

end Canon

end
