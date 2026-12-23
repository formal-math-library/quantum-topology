import Canon.Models.TangleStacking.StackMove
import Canon.Models.TangleStacking.StackingUnique

open Set Topology RibbonTangle
open scoped unitInterval

noncomputable section

namespace TangleStacking

universe w

variable {Lab : Type w}

/-- `A` is `B` up to a label-preserving renumbering of the components and a reparametrisation of
each; on an annulus the reparametrisation keeps the side `s = 0` and turns once. These are the
clauses of `RibbonTangle.Isotopic` with the constant isotopy. -/
def IsReparam (A B : RibbonTangle Lab) : Prop :=
  A.source = B.source ∧ A.target = B.target ∧
    ∃ (eb : Fin A.bands ≃ Fin B.bands) (ea : Fin A.annuli ≃ Fin B.annuli)
      (ρb : Fin A.bands → (I × I ≃ₜ I × I)) (ρa : Fin A.annuli → (Circle × I ≃ₜ Circle × I)),
      (∀ c, B.label (Sum.map eb ea c) = A.label c) ∧
      (∀ b p, A.toFun (.inl (b, p)) = B.toFun (.inl (eb b, ρb b p))) ∧
      (∀ j p, A.toFun (.inr (j, p)) = B.toFun (.inr (ea j, ρa j p))) ∧
      ∀ j, (∀ z, (ρa j (z, 0)).2 = 0) ∧ ∃ Θ : C(ℝ × I, ℝ),
        (∀ θ s, (ρa j (Circle.exp θ, s)).1 = Circle.exp (Θ (θ, s))) ∧
        ∀ s, Θ (2 * Real.pi, s) = Θ (0, s) + 2 * Real.pi

/-- A reparametrisation is an isotopy (by the constant isotopy). -/
theorem IsReparam.isotopic {A B : RibbonTangle Lab} (h : IsReparam A B) : A.Isotopic B := by
  obtain ⟨hs, ht, eb, ea, ρb, ρa, hl, hb, ha, hann⟩ := h
  exact ⟨hs, ht, Prod.snd, eb, ea, ρb, ρa, contDiff_snd,
    fun t => ⟨id, contDiff_id, fun p => rfl, fun p => rfl⟩, fun p => rfl,
    ⟨1, one_pos, fun _ _ _ => rfl⟩, hl, hb, ha, hann⟩

/-- The labelled points of a tangle: each point with the label of its component. -/
def labelledPoints (T : RibbonTangle Lab) : Set ((ℝ × ℝ × ℝ) × Lab) :=
  range fun x => (T.toFun x, T.label (compOf x))

/-- The labelled points of a tangle assembled from `F` are the constant flags in `F`. -/
theorem mem_labelledPoints_iff {T : RibbonTangle Lab} {F : Set ((I → ℝ × ℝ × ℝ) × Lab)}
    (h : T.IsAssembledFrom F) (y : ℝ × ℝ × ℝ) (l : Lab) :
    (y, l) ∈ labelledPoints T ↔ ((fun _ : I => y), l) ∈ F := by
  constructor
  · rintro ⟨x, hx⟩
    simp only [Prod.mk.injEq] at hx
    obtain ⟨rfl, rfl⟩ := hx
    exact const_mem_of_isAssembledFrom h x
  · intro hF
    obtain ⟨c, γ, hγ, hq⟩ := mem_iUnion.1 (h.1 hF)
    refine ⟨γ 0, ?_⟩
    have h1 := congrFun (congrArg Prod.fst hq) 0
    have h2 := congrArg Prod.snd hq
    simp only [Function.comp_apply] at h1 h2
    show (T.toFun (γ 0), T.label (compOf (γ 0))) = (y, l)
    rw [compOf_of_mem_forwardPaths hγ 0]
    exact Prod.ext h1.symm h2.symm

/-- A constant flag is a flag of `T` carried by `S` exactly when its point is `S` of a point of
`T` with that label. -/
theorem const_mem_flagMap_iff (T : RibbonTangle Lab) (S : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ)
    (y : ℝ × ℝ × ℝ) (l : Lab) :
    ((fun _ : I => y), l) ∈ flagMap S '' ⋃ c, T.flagsOf c ↔
      ∃ z, (z, l) ∈ labelledPoints T ∧ S z = y := by
  constructor
  · rintro ⟨q, hq, hqe⟩
    obtain ⟨c, γ, hγ, rfl⟩ := mem_iUnion.1 hq
    have h1 := congrFun (congrArg Prod.fst hqe) 0
    have h2 := congrArg Prod.snd hqe
    simp only [flagMap, Function.comp_apply] at h1 h2
    refine ⟨T.toFun (γ 0), ⟨γ 0, ?_⟩, h1⟩
    show (T.toFun (γ 0), T.label (compOf (γ 0))) = (T.toFun (γ 0), l)
    rw [compOf_of_mem_forwardPaths hγ 0, h2]
  · rintro ⟨z, ⟨x, hx⟩, rfl⟩
    simp only [Prod.mk.injEq] at hx
    obtain ⟨rfl, rfl⟩ := hx
    exact ⟨_, mem_iUnion.2 ⟨compOf x, _, const_mem_forwardPaths x, rfl⟩, rfl⟩

/-- The labelled points of a stacking are those of its two factors, squeezed into the two
halves. -/
theorem mem_labelledPoints_of_isStacking {T₁ T₂ T : RibbonTangle Lab} (h : T₁.IsStacking T₂ T)
    (y : ℝ × ℝ × ℝ) (l : Lab) :
    (y, l) ∈ labelledPoints T ↔ (∃ z, (z, l) ∈ labelledPoints T₁ ∧ lowSq z = y) ∨
      ∃ z, (z, l) ∈ labelledPoints T₂ ∧ upSq z = y := by
  rw [isStacking_iff] at h
  rw [mem_labelledPoints_iff h, mem_union, const_mem_flagMap_iff, const_mem_flagMap_iff]

/-- A reparametrisation has the same labelled points. -/
theorem labelledPoints_eq_of_isReparam {A B : RibbonTangle Lab} (h : IsReparam A B) :
    labelledPoints A = labelledPoints B := by
  obtain ⟨-, -, eb, ea, ρb, ρa, hl, hb, ha, -⟩ := h
  ext ⟨y, l⟩
  constructor
  · rintro ⟨x, hx⟩
    rw [← hx]
    rcases x with ⟨b, p⟩ | ⟨j, q⟩
    · exact ⟨.inl (eb b, ρb b p), Prod.ext (hb b p).symm (hl (.inl b))⟩
    · exact ⟨.inr (ea j, ρa j q), Prod.ext (ha j q).symm (hl (.inr j))⟩
  · rintro ⟨x, hx⟩
    rw [← hx]
    rcases x with ⟨b', p'⟩ | ⟨j', q'⟩
    · obtain ⟨b, rfl⟩ := eb.surjective b'
      obtain ⟨p, rfl⟩ := (ρb b).surjective p'
      exact ⟨.inl (b, p), Prod.ext (hb b p) (hl (.inl b)).symm⟩
    · obtain ⟨j, rfl⟩ := ea.surjective j'
      obtain ⟨q, rfl⟩ := (ρa j).surjective q'
      exact ⟨.inr (j, q), Prod.ext (ha j q) (hl (.inr j)).symm⟩

/-- Two stackings of reparametrised factors have the same labelled points. -/
theorem labelledPoints_eq_of_isStacking {A₁ A₂ A B₁ B₂ B : RibbonTangle Lab}
    (h₁ : IsReparam A₁ B₁) (h₂ : IsReparam A₂ B₂) (h : A₁.IsStacking A₂ A)
    (h' : B₁.IsStacking B₂ B) : labelledPoints A = labelledPoints B := by
  ext ⟨y, l⟩
  rw [mem_labelledPoints_of_isStacking h, mem_labelledPoints_of_isStacking h',
    labelledPoints_eq_of_isReparam h₁, labelledPoints_eq_of_isReparam h₂]

/-- Two tangles with the same labelled points have the same points. -/
theorem range_eq_of_labelledPoints_eq {A B : RibbonTangle Lab}
    (h : labelledPoints A = labelledPoints B) : range A.toFun = range B.toFun := by
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    have hm : (A.toFun x, A.label (compOf x)) ∈ labelledPoints B := by
      rw [← h]
      exact ⟨x, rfl⟩
    obtain ⟨x', hx'⟩ := hm
    exact ⟨x', congrArg Prod.fst hx'⟩
  · rintro ⟨x, rfl⟩
    have hm : (B.toFun x, B.label (compOf x)) ∈ labelledPoints A := by
      rw [h]
      exact ⟨x, rfl⟩
    obtain ⟨x', hx'⟩ := hm
    exact ⟨x', congrArg Prod.fst hx'⟩

/-- Two tangles with the same labelled points give corresponding components the same label. -/
theorem label_sumMap_of_labelledPoints_eq {A B : RibbonTangle Lab}
    (h : labelledPoints A = labelledPoints B) (c : Fin A.bands ⊕ Fin A.annuli) :
    B.label (Sum.map (bandEquiv (range_eq_of_labelledPoints_eq h))
      (annulusEquiv (range_eq_of_labelledPoints_eq h)) c) = A.label c := by
  set hK := range_eq_of_labelledPoints_eq h
  obtain ⟨y, hy⟩ := compImage_nonempty A c
  obtain ⟨x, hxc, rfl⟩ := exists_of_mem_compImage hy
  have hm : (A.toFun x, A.label (compOf x)) ∈ labelledPoints B := by
    rw [← h]
    exact ⟨x, rfl⟩
  obtain ⟨x', hx'⟩ := hm
  simp only [Prod.mk.injEq] at hx'
  have h1 : B.toFun x' ∈ compImage B (compOf x') := mem_compImage_compOf B x'
  have h2 : B.toFun x' ∈ compImage B (Sum.map (bandEquiv hK) (annulusEquiv hK) c) := by
    rw [← compImage_sumMap hK c, hx'.1]
    exact hy
  have hcc : compOf x' = Sum.map (bandEquiv hK) (annulusEquiv hK) c := by
    by_contra hne
    exact Set.disjoint_left.1 (disjoint_compImage B hne) h1 h2
  rw [← hcc, hx'.2, hxc]

/-- Two tangles with the same ends and the same labelled points are isotopic by the constant
isotopy, provided that the reparametrisation between any two annuli with the same image keeps
the side `s = 0` and turns once. -/
theorem isotopic_of_labelledPoints_eq {A B : RibbonTangle Lab}
    (h : labelledPoints A = labelledPoints B) (hs : A.source = B.source)
    (ht : A.target = B.target)
    (hann : ∀ (j : Fin A.annuli) (j' : Fin B.annuli) (ρ : Circle × I ≃ₜ Circle × I),
      (∀ q, A.toFun (.inr (j, q)) = B.toFun (.inr (j', ρ q))) →
      (∀ z, (ρ (z, 0)).2 = 0) ∧ ∃ Θ : C(ℝ × I, ℝ),
        (∀ θ s, (ρ (Circle.exp θ, s)).1 = Circle.exp (Θ (θ, s))) ∧
        ∀ s, Θ (2 * Real.pi, s) = Θ (0, s) + 2 * Real.pi) :
    A.Isotopic B := by
  set hK := range_eq_of_labelledPoints_eq h
  have hρb : ∀ b : Fin A.bands, ∃ ρ : I × I ≃ₜ I × I,
      ∀ p, A.toFun (.inl (b, p)) = B.toFun (.inl (bandEquiv hK b, ρ p)) := fun b => by
    have hc : ∀ (S : RibbonTangle Lab) (c : Fin S.bands),
        Continuous fun p : I × I => S.toFun (.inl (c, p)) := fun S c =>
      S.toFun.continuous.comp (continuous_inl.comp (continuous_const.prodMk continuous_id))
    have hi : ∀ (S : RibbonTangle Lab) (c : Fin S.bands),
        Function.Injective fun p : I × I => S.toFun (.inl (c, p)) := fun S c p p' hpp => by
      have := S.isEmbedding.injective hpp
      simp only [Sum.inl.injEq, Prod.mk.injEq, true_and] at this
      exact this
    exact exists_homeomorph_of_range_eq (hc A b) (hi A b) (hc B _) (hi B _)
      (compImage_bandEquiv hK b)
  have hρa : ∀ j : Fin A.annuli, ∃ ρ : Circle × I ≃ₜ Circle × I,
      ∀ q, A.toFun (.inr (j, q)) = B.toFun (.inr (annulusEquiv hK j, ρ q)) := fun j => by
    have hc : ∀ (S : RibbonTangle Lab) (c : Fin S.annuli),
        Continuous fun q : Circle × I => S.toFun (.inr (c, q)) := fun S c =>
      S.toFun.continuous.comp (continuous_inr.comp (continuous_const.prodMk continuous_id))
    have hi : ∀ (S : RibbonTangle Lab) (c : Fin S.annuli),
        Function.Injective fun q : Circle × I => S.toFun (.inr (c, q)) := fun S c q q' hqq => by
      have := S.isEmbedding.injective hqq
      simp only [Sum.inr.injEq, Prod.mk.injEq, true_and] at this
      exact this
    exact exists_homeomorph_of_range_eq (hc A j) (hi A j) (hc B _) (hi B _)
      (compImage_annulusEquiv hK j)
  choose ρb hb using hρb
  choose ρa ha using hρa
  exact ⟨hs, ht, Prod.snd, bandEquiv hK, annulusEquiv hK, ρb, ρa, contDiff_snd,
    fun t => ⟨id, contDiff_id, fun p => rfl, fun p => rfl⟩, fun p => rfl,
    ⟨1, one_pos, fun _ _ _ => rfl⟩, label_sumMap_of_labelledPoints_eq h,
    fun b p => (hb b p).symm ▸ rfl, fun j q => (ha j q).symm ▸ rfl,
    fun j => hann j _ (ρa j) (ha j)⟩

end TangleStacking
