/-
Product regions and balls in a Hausdorff space, and how they absorb one another.
-/
import Canon.Lemmas.Topology.BallGluing
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Piecewise

/-!
# Product regions and balls

A product region of cross-section `S` in a space `X` is a subset parametrised by `S × [0, 1]`; its
two ends are the images of `S × 0` and `S × 1`.  A ball is a subset parametrised by a closed unit
ball, with the image of the unit sphere as its rim.

* `NecksCaps.IsProductBetween.symm`, `NecksCaps.IsProductBetween.union`: product regions can be
  turned round and two of them with one end in common make one.
* `NecksCaps.IsBallWith.union_product`: a ball and a product region glued along the rim make a
  ball.
* `NecksCaps.nonempty_homeomorph_sphere_of_balls`: two balls with one rim make a sphere.
* `NecksCaps.isProductBetween_band`: the band between two graphs in a product chart is a product
  region.
-/

open Set Metric Topology

noncomputable section

namespace NecksCaps

variable {S X : Type*} [TopologicalSpace S] [TopologicalSpace X]

variable (S) in
/-- The set `K` is the image of an embedding of `S × [0, 1]` with ends `A` and `B`. -/
def IsProductBetween (K A B : Set X) : Prop :=
  ∃ e : S × Icc (0 : ℝ) 1 → X, IsEmbedding e ∧ range e = K ∧
    range (fun θ => e (θ, ⟨0, left_mem_Icc.2 zero_le_one⟩)) = A ∧
    range (fun θ => e (θ, ⟨1, right_mem_Icc.2 zero_le_one⟩)) = B

section Product

variable {K L A B C : Set X}

/-- A product region turned round. -/
theorem IsProductBetween.symm (h : IsProductBetween S K A B) : IsProductBetween S K B A := by
  obtain ⟨e, he, rfl, rfl, rfl⟩ := h
  let r : Icc (0 : ℝ) 1 ≃ₜ Icc (0 : ℝ) 1 := (Homeomorph.subLeft (1 : ℝ)).subtype fun t => by
    simp only [Homeomorph.coe_subLeft, mem_Icc]
    constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
  let R : S × Icc (0 : ℝ) 1 ≃ₜ S × Icc (0 : ℝ) 1 := (Homeomorph.refl S).prodCongr r
  refine ⟨e ∘ R, he.comp R.isEmbedding, R.surjective.range_comp e, ?_, ?_⟩
  · refine congrArg range (funext fun θ => congrArg e (Prod.ext rfl (Subtype.ext ?_)))
    show (1 : ℝ) - 0 = 1
    exact sub_zero 1
  · refine congrArg range (funext fun θ => congrArg e (Prod.ext rfl (Subtype.ext ?_)))
    show (1 : ℝ) - 1 = 0
    exact sub_self 1

/-- The ends of a product region lie in it. -/
theorem IsProductBetween.left_subset (h : IsProductBetween S K A B) : A ⊆ K := by
  obtain ⟨e, -, rfl, rfl, -⟩ := h
  rintro _ ⟨θ, rfl⟩
  exact mem_range_self _

/-- The ends of a product region lie in it. -/
theorem IsProductBetween.right_subset (h : IsProductBetween S K A B) : B ⊆ K :=
  h.symm.left_subset

/-- The two ends of a product region are disjoint. -/
theorem IsProductBetween.disjoint_ends (h : IsProductBetween S K A B) : Disjoint A B := by
  obtain ⟨e, he, -, rfl, rfl⟩ := h
  rw [disjoint_left]
  rintro _ ⟨θ, rfl⟩ ⟨θ', hθ⟩
  exact one_ne_zero (congrArg (fun p : S × Icc (0 : ℝ) 1 => (p.2 : ℝ)) (he.injective hθ))

variable [CompactSpace S] [T2Space X]

omit [T2Space X] in
/-- A product region is compact. -/
theorem IsProductBetween.isCompact (h : IsProductBetween S K A B) : IsCompact K := by
  obtain ⟨e, he, rfl, -, -⟩ := h
  exact isCompact_range he.continuous

/-- Two product regions that meet in an end of both make one product region. -/
theorem IsProductBetween.union (h₁ : IsProductBetween S K A B) (h₂ : IsProductBetween S L B C)
    (hKL : K ∩ L = B) : IsProductBetween S (K ∪ L) A C := by
  obtain ⟨e, he, rfl, rfl, rfl⟩ := h₁
  obtain ⟨f, hf, rfl, hB, rfl⟩ := h₂
  set i₀ : Icc (0 : ℝ) 1 := ⟨0, left_mem_Icc.2 zero_le_one⟩
  set i₁ : Icc (0 : ℝ) 1 := ⟨1, right_mem_Icc.2 zero_le_one⟩
  have hm : ∀ θ, ∃ θ', f (θ', i₀) = e (θ, i₁) := fun θ =>
    mem_range.1 (hB.symm.le (mem_range_self θ))
  choose h hh using hm
  have hcont : Continuous h := by
    have hc : Continuous fun θ : S => f (h θ, i₀) := by
      simp only [hh]
      exact he.continuous.comp (continuous_id.prodMk continuous_const)
    exact ((hf.comp (isEmbedding_prodMkLeft i₀)).isInducing.continuous_iff).2 hc
  have hinj : Function.Injective h := fun θ θ' hθ => by
    have : e (θ, i₁) = e (θ', i₁) := by rw [← hh, ← hh, hθ]
    exact congrArg Prod.fst (he.injective this)
  have hsurj : Function.Surjective h := fun θ' => by
    obtain ⟨θ, hθ⟩ := mem_range.1 (hB.le (mem_range_self θ'))
    refine ⟨θ, ?_⟩
    have : f (h θ, i₀) = f (θ', i₀) := by rw [hh]; exact hθ
    exact congrArg Prod.fst (hf.injective this)
  let p : S × Icc (0 : ℝ) 1 → S × Icc (0 : ℝ) 1 := fun q =>
    (q.1, projIcc 0 1 zero_le_one (2 * (q.2 : ℝ)))
  let q' : S × Icc (0 : ℝ) 1 → S × Icc (0 : ℝ) 1 := fun q =>
    (h q.1, projIcc 0 1 zero_le_one (2 * (q.2 : ℝ) - 1))
  let g : S × Icc (0 : ℝ) 1 → X := fun q => if (q.2 : ℝ) ≤ 1 / 2 then e (p q) else f (q' q)
  have hgp : ∀ q : S × Icc (0 : ℝ) 1, (q.2 : ℝ) ≤ 1 / 2 → g q = e (p q) := fun q hq => if_pos hq
  have hgq : ∀ q : S × Icc (0 : ℝ) 1, 1 / 2 ≤ (q.2 : ℝ) → g q = f (q' q) := fun q hq => by
    rcases lt_or_eq_of_le hq with hlt | heq
    · exact if_neg (not_le.2 hlt)
    · rw [hgp q heq.ge]
      show e (q.1, projIcc 0 1 zero_le_one (2 * (q.2 : ℝ))) =
        f (h q.1, projIcc 0 1 zero_le_one (2 * (q.2 : ℝ) - 1))
      rw [projIcc_of_right_le zero_le_one (by linarith),
        projIcc_of_le_left zero_le_one (by linarith)]
      exact (hh q.1).symm
  have hp : Continuous p := continuous_fst.prodMk (continuous_projIcc.comp (by fun_prop))
  have hq' : Continuous q' :=
    (hcont.comp continuous_fst).prodMk (continuous_projIcc.comp (by fun_prop))
  have hg : Continuous g := by
    refine continuous_if_le (by fun_prop) continuous_const
      (he.continuous.comp hp).continuousOn (hf.continuous.comp hq').continuousOn fun q hq => ?_
    rw [← hgp q hq.le, hgq q hq.ge]
  have hginj : Function.Injective g := by
    have key : ∀ a b : S × Icc (0 : ℝ) 1, (a.2 : ℝ) ≤ 1 / 2 → 1 / 2 ≤ (b.2 : ℝ) →
        g a = g b → a = b := fun a b ha hb hab => by
      rw [hgp a ha, hgq b hb] at hab
      obtain ⟨θ, hθ⟩ := hKL.le ⟨mem_range_self (p a), hab ▸ mem_range_self (q' b)⟩
      have h₁ := he.injective hθ
      have h₂ : q' b = (h θ, i₀) := hf.injective (by rw [← hab, hh]; exact hθ.symm)
      have e₁ : θ = a.1 := congrArg Prod.fst h₁
      have e₂ : (projIcc 0 1 zero_le_one (2 * (a.2 : ℝ)) : ℝ) = 1 :=
        (congrArg (fun z : S × Icc (0 : ℝ) 1 => (z.2 : ℝ)) h₁).symm
      have e₃ : (projIcc 0 1 zero_le_one (2 * (b.2 : ℝ) - 1) : ℝ) = 0 :=
        congrArg (fun z : S × Icc (0 : ℝ) 1 => (z.2 : ℝ)) h₂
      have e₄ : h b.1 = h θ := congrArg Prod.fst h₂
      rw [projIcc_of_mem zero_le_one ⟨by linarith [a.2.2.1], by linarith⟩] at e₂
      rw [projIcc_of_mem zero_le_one ⟨by linarith, by linarith [b.2.2.2]⟩] at e₃
      refine Prod.ext (e₁.symm.trans (hinj e₄).symm) (Subtype.ext ?_)
      simp only at e₂ e₃
      linarith
    intro a b hab
    rcases le_total (a.2 : ℝ) (1 / 2) with ha | ha <;> rcases le_total (b.2 : ℝ) (1 / 2) with hb | hb
    · rw [hgp a ha, hgp b hb] at hab
      have hab' := he.injective hab
      have e₁ : (projIcc 0 1 zero_le_one (2 * (a.2 : ℝ)) : ℝ) =
          projIcc 0 1 zero_le_one (2 * (b.2 : ℝ)) :=
        congrArg (fun z : S × Icc (0 : ℝ) 1 => (z.2 : ℝ)) hab'
      rw [projIcc_of_mem zero_le_one ⟨by linarith [a.2.2.1], by linarith⟩,
        projIcc_of_mem zero_le_one ⟨by linarith [b.2.2.1], by linarith⟩] at e₁
      refine Prod.ext (congrArg (fun z : S × Icc (0 : ℝ) 1 => z.1) hab' : _) (Subtype.ext ?_)
      simp only at e₁
      linarith
    · exact key a b ha hb hab
    · exact (key b a hb ha hab.symm).symm
    · rw [hgq a ha, hgq b hb] at hab
      have hab' := hf.injective hab
      have e₁ : (projIcc 0 1 zero_le_one (2 * (a.2 : ℝ) - 1) : ℝ) =
          projIcc 0 1 zero_le_one (2 * (b.2 : ℝ) - 1) :=
        congrArg (fun z : S × Icc (0 : ℝ) 1 => (z.2 : ℝ)) hab'
      rw [projIcc_of_mem zero_le_one ⟨by linarith, by linarith [a.2.2.2]⟩,
        projIcc_of_mem zero_le_one ⟨by linarith, by linarith [b.2.2.2]⟩] at e₁
      refine Prod.ext (hinj (congrArg (fun z : S × Icc (0 : ℝ) 1 => z.1) hab')) (Subtype.ext ?_)
      simp only at e₁
      linarith
  refine ⟨g, (hg.isClosedEmbedding hginj).isEmbedding, ?_, ?_, ?_⟩
  · refine subset_antisymm ?_ (union_subset ?_ ?_)
    · rintro _ ⟨q, rfl⟩
      rcases le_total (q.2 : ℝ) (1 / 2) with hq | hq
      · exact Or.inl ⟨_, (hgp q hq).symm⟩
      · exact Or.inr ⟨_, (hgq q hq).symm⟩
    · rintro _ ⟨⟨θ, t⟩, rfl⟩
      refine ⟨(θ, ⟨(t : ℝ) / 2, by linarith [t.2.1], by linarith [t.2.2]⟩), ?_⟩
      rw [hgp _ (by show (t : ℝ) / 2 ≤ 1 / 2; linarith [t.2.2])]
      refine congrArg e (Prod.ext rfl ?_)
      show projIcc 0 1 zero_le_one (2 * ((t : ℝ) / 2)) = t
      rw [show 2 * ((t : ℝ) / 2) = t by ring, projIcc_val]
    · rintro _ ⟨⟨θ, t⟩, rfl⟩
      obtain ⟨θ₀, rfl⟩ := hsurj θ
      refine ⟨(θ₀, ⟨((t : ℝ) + 1) / 2, by linarith [t.2.1], by linarith [t.2.2]⟩), ?_⟩
      rw [hgq _ (by show 1 / 2 ≤ ((t : ℝ) + 1) / 2; linarith [t.2.1])]
      refine congrArg f (Prod.ext rfl ?_)
      show projIcc 0 1 zero_le_one (2 * (((t : ℝ) + 1) / 2) - 1) = t
      rw [show 2 * (((t : ℝ) + 1) / 2) - 1 = t by ring, projIcc_val]
  · refine congrArg range (funext fun θ => ?_)
    rw [hgp (θ, i₀) (by show (0 : ℝ) ≤ 1 / 2; norm_num)]
    refine congrArg e (Prod.ext rfl ?_)
    exact projIcc_of_le_left zero_le_one (by show 2 * (0 : ℝ) ≤ 0; norm_num)
  · rw [← hsurj.range_comp (fun θ => f (θ, i₁))]
    refine congrArg range (funext fun θ => ?_)
    rw [hgq (θ, i₁) (by show 1 / 2 ≤ (1 : ℝ); norm_num)]
    refine congrArg f (Prod.ext rfl ?_)
    exact projIcc_of_right_le zero_le_one (by show (1 : ℝ) ≤ 2 * 1 - 1; norm_num)

end Product

section Ball

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

variable (F) in
/-- The set `K` is the image of an embedded closed unit ball of `F` with rim `A`. -/
def IsBallWith (K A : Set X) : Prop :=
  ∃ b : closedBall (0 : F) 1 → X, IsEmbedding b ∧ range b = K ∧
    range (fun θ : sphere (0 : F) 1 => b ⟨θ, sphere_subset_closedBall θ.2⟩) = A

variable {K L A B : Set X}

omit [NormedSpace ℝ F] in
/-- The rim of a ball lies in it. -/
theorem IsBallWith.rim_subset (h : IsBallWith F K A) : A ⊆ K := by
  obtain ⟨b, -, rfl, rfl⟩ := h
  rintro _ ⟨θ, rfl⟩
  exact mem_range_self _

variable [FiniteDimensional ℝ F] [T2Space X]

/-- A ball and a product region glued along the rim make a ball. -/
theorem IsBallWith.union_product (h₁ : IsBallWith F K A)
    (h₂ : IsProductBetween (sphere (0 : F) 1) L A B) (hKL : K ∩ L = A) :
    IsBallWith F (K ∪ L) B := by
  classical
  obtain ⟨b, hb, rfl, rfl⟩ := h₁
  obtain ⟨f, hf, rfl, hA, rfl⟩ := h₂
  have : ProperSpace F := FiniteDimensional.proper_real F
  set i₀ : Icc (0 : ℝ) 1 := ⟨0, left_mem_Icc.2 zero_le_one⟩
  set i₁ : Icc (0 : ℝ) 1 := ⟨1, right_mem_Icc.2 zero_le_one⟩
  let bs : sphere (0 : F) 1 → X := fun θ => b ⟨θ, sphere_subset_closedBall θ.2⟩
  have hm : ∀ θ, ∃ θ', f (θ', i₀) = bs θ := fun θ =>
    mem_range.1 (hA.symm.le (mem_range_self θ))
  choose h hh using hm
  have hbs : Continuous bs :=
    hb.continuous.comp (continuous_subtype_val.subtype_mk _)
  have hcont : Continuous h := by
    have hc : Continuous fun θ => f (h θ, i₀) := by simpa only [hh] using hbs
    exact ((hf.comp (isEmbedding_prodMkLeft i₀)).isInducing.continuous_iff).2 hc
  have hinj : Function.Injective h := fun θ θ' hθ => by
    have h' : bs θ = bs θ' := by rw [← hh, ← hh, hθ]
    exact Subtype.ext (congrArg Subtype.val (hb.injective h' : _) :)
  have hsurj : Function.Surjective h := fun θ' => by
    obtain ⟨θ, hθ⟩ := mem_range.1 (hA.le (mem_range_self θ'))
    refine ⟨θ, ?_⟩
    have h' : f (h θ, i₀) = f (θ', i₀) := by rw [hh]; exact hθ
    exact congrArg Prod.fst (hf.injective h')
  -- the inner half and the shell
  let inner : closedBall (0 : F) 1 → X := fun x =>
    if hx : ‖(x : F)‖ ≤ 1 / 2 then b ⟨(2 : ℝ) • (x : F), mem_closedBall_zero_iff.2 (by
      rw [norm_smul, Real.norm_ofNat]; linarith)⟩ else b x
  let out : {x : closedBall (0 : F) 1 // 1 / 2 ≤ ‖(x : F)‖} → sphere (0 : F) 1 × Icc (0 : ℝ) 1 :=
    fun x => (h ⟨‖(x.1 : F)‖⁻¹ • (x.1 : F), mem_sphere_zero_iff_norm.2 (by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀]; linarith [x.2])⟩,
      ⟨2 * ‖(x.1 : F)‖ - 1, by linarith [x.2],
        by linarith [mem_closedBall_zero_iff.1 x.1.2]⟩)
  let g : closedBall (0 : F) 1 → X := fun x =>
    if hx : 1 / 2 ≤ ‖(x : F)‖ then f (out ⟨x, hx⟩) else inner x
  have hgout : ∀ (x : closedBall (0 : F) 1) (hx : 1 / 2 ≤ ‖(x : F)‖), g x = f (out ⟨x, hx⟩) :=
    fun x hx => dif_pos hx
  have hgin : ∀ (x : closedBall (0 : F) 1) (hx : ‖(x : F)‖ ≤ 1 / 2),
      g x = b ⟨(2 : ℝ) • (x : F), mem_closedBall_zero_iff.2 (by
        rw [norm_smul, Real.norm_ofNat]; linarith)⟩ := fun x hx => by
    by_cases hx' : 1 / 2 ≤ ‖(x : F)‖
    · rw [hgout x hx']
      have hn : ‖(x : F)‖ = 1 / 2 := le_antisymm hx hx'
      have h0 : (out ⟨x, hx'⟩).2 = i₀ :=
        Subtype.ext (by show 2 * ‖(x : F)‖ - 1 = 0; rw [hn]; ring)
      rw [show out ⟨x, hx'⟩ = ((out ⟨x, hx'⟩).1, i₀) from Prod.ext rfl h0, hh]
      refine congrArg b (Subtype.ext ?_)
      show ‖(x : F)‖⁻¹ • (x : F) = (2 : ℝ) • (x : F)
      rw [hn]; norm_num
    · rw [show g x = inner x from dif_neg hx']
      exact dif_pos hx
  have hgc : Continuous g := by
    have hout : Continuous out := by
      refine ((hcont.comp (Continuous.subtype_mk ?_ _)).prodMk (Continuous.subtype_mk ?_ _))
      · exact ((continuous_norm.comp (continuous_subtype_val.comp continuous_subtype_val)).inv₀
          fun x => by have := x.2; simp only [Function.comp_apply]; linarith).smul
          (continuous_subtype_val.comp continuous_subtype_val)
      · fun_prop
    have hn : Continuous fun x : closedBall (0 : F) 1 => ‖(x : F)‖ :=
      continuous_norm.comp continuous_subtype_val
    have hcov : {x : closedBall (0 : F) 1 | 1 / 2 ≤ ‖(x : F)‖} ∪ {x | ‖(x : F)‖ ≤ 1 / 2} = univ :=
      eq_univ_of_forall fun x => le_total (1 / 2) ‖(x : F)‖
    rw [← continuousOn_univ, ← hcov]
    refine ContinuousOn.union_of_isClosed ?_ ?_ (isClosed_le continuous_const hn)
      (isClosed_le hn continuous_const)
    · rw [continuousOn_iff_continuous_domRestrict]
      exact (hf.continuous.comp hout).congr fun x => (hgout x.1 x.2).symm
    · rw [continuousOn_iff_continuous_domRestrict]
      let two : {x : closedBall (0 : F) 1 | ‖(x : F)‖ ≤ 1 / 2} → closedBall (0 : F) 1 := fun x =>
        ⟨(2 : ℝ) • (x.1 : F), mem_closedBall_zero_iff.2 (by
          have := x.2; simp only [mem_ofPred_eq] at this
          rw [norm_smul, Real.norm_ofNat]; linarith)⟩
      exact (hb.continuous.comp (f := two) (((continuous_subtype_val.comp
        continuous_subtype_val).const_smul (2 : ℝ)).subtype_mk _)).congr
        fun x => (hgin x.1 x.2).symm
  have hginj : Function.Injective g := by
    have key : ∀ x y : closedBall (0 : F) 1, ‖(x : F)‖ ≤ 1 / 2 → 1 / 2 ≤ ‖(y : F)‖ →
        g x = g y → x = y := fun x y hx hy hxy => by
      rw [hgin x hx, hgout y hy] at hxy
      obtain ⟨θ, hθ⟩ := hKL.le (show f (out ⟨y, hy⟩) ∈ range b ∩ range f from
        ⟨⟨_, hxy⟩, mem_range_self _⟩)
      have e₁ : (θ : F) = (2 : ℝ) • (x : F) :=
        congrArg Subtype.val (hb.injective (hθ.trans hxy.symm))
      have e₂ : out ⟨y, hy⟩ = (h θ, i₀) := hf.injective (by rw [hh]; exact hθ.symm)
      have e₃ : 2 * ‖(y : F)‖ - 1 = 0 :=
        congrArg (fun z : sphere (0 : F) 1 × Icc (0 : ℝ) 1 => (z.2 : ℝ)) e₂
      have e₄ : ‖(y : F)‖⁻¹ • (y : F) = θ := congrArg Subtype.val (hinj (congrArg Prod.fst e₂))
      rw [show ‖(y : F)‖ = 1 / 2 by linarith, one_div, inv_inv, e₁] at e₄
      exact Subtype.ext (smul_right_injective F (two_ne_zero (α := ℝ)) e₄).symm
    intro x y hxy
    rcases le_total ‖(x : F)‖ (1 / 2) with hx | hx <;>
      rcases le_total ‖(y : F)‖ (1 / 2) with hy | hy
    · rw [hgin x hx, hgin y hy] at hxy
      exact Subtype.ext (smul_right_injective F (two_ne_zero (α := ℝ))
        (congrArg Subtype.val (hb.injective hxy)))
    · exact key x y hx hy hxy
    · exact (key y x hy hx hxy.symm).symm
    · rw [hgout x hx, hgout y hy] at hxy
      have e₂ := hf.injective hxy
      have e₃ : 2 * ‖(x : F)‖ - 1 = 2 * ‖(y : F)‖ - 1 :=
        congrArg (fun z : sphere (0 : F) 1 × Icc (0 : ℝ) 1 => (z.2 : ℝ)) e₂
      have e₄ : ‖(x : F)‖⁻¹ • (x : F) = ‖(y : F)‖⁻¹ • (y : F) :=
        congrArg Subtype.val (hinj (congrArg Prod.fst e₂))
      rw [show ‖(y : F)‖ = ‖(x : F)‖ by linarith] at e₄
      exact Subtype.ext (smul_right_injective F (inv_ne_zero (by linarith)) e₄)
  have : CompactSpace (closedBall (0 : F) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  refine ⟨g, (hgc.isClosedEmbedding hginj).isEmbedding, ?_, ?_⟩
  · refine subset_antisymm ?_ (union_subset ?_ ?_)
    · rintro _ ⟨x, rfl⟩
      rcases le_total ‖(x : F)‖ (1 / 2) with hx | hx
      · exact Or.inl ⟨_, (hgin x hx).symm⟩
      · exact Or.inr ⟨_, (hgout x hx).symm⟩
    · rintro _ ⟨x, rfl⟩
      have hx : ‖(x : F)‖ ≤ 1 := mem_closedBall_zero_iff.1 x.2
      have hn : ‖(1 / 2 : ℝ) • (x : F)‖ ≤ 1 / 2 := by
        rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]; linarith
      refine ⟨⟨(1 / 2 : ℝ) • (x : F), mem_closedBall_zero_iff.2 (by linarith)⟩, ?_⟩
      rw [hgin _ hn]
      exact congrArg b (Subtype.ext (by simp [smul_smul]))
    · rintro _ ⟨⟨θ, t⟩, rfl⟩
      obtain ⟨θ₀, rfl⟩ := hsurj θ
      have hθ₀ : ‖(θ₀ : F)‖ = 1 := mem_sphere_zero_iff_norm.1 θ₀.2
      have hn : ‖(((t : ℝ) + 1) / 2) • (θ₀ : F)‖ = ((t : ℝ) + 1) / 2 := by
        rw [norm_smul, hθ₀, mul_one, Real.norm_of_nonneg (by linarith [t.2.1])]
      refine ⟨⟨(((t : ℝ) + 1) / 2) • (θ₀ : F),
        mem_closedBall_zero_iff.2 (by rw [hn]; linarith [t.2.2])⟩, ?_⟩
      rw [hgout _ (by rw [hn]; linarith [t.2.1])]
      refine congrArg f (Prod.ext (congrArg h (Subtype.ext ?_)) (Subtype.ext ?_))
      · show ‖(((t : ℝ) + 1) / 2) • (θ₀ : F)‖⁻¹ • (((t : ℝ) + 1) / 2) • (θ₀ : F) = θ₀
        rw [hn, smul_smul, inv_mul_cancel₀ (by linarith [t.2.1]), one_smul]
      · show 2 * ‖(((t : ℝ) + 1) / 2) • (θ₀ : F)‖ - 1 = t
        rw [hn]; ring
  · rw [← hsurj.range_comp (fun θ => f (θ, i₁))]
    refine congrArg range (funext fun θ => ?_)
    have hθ : ‖(θ : F)‖ = 1 := mem_sphere_zero_iff_norm.1 θ.2
    rw [hgout _ (by show 1 / 2 ≤ ‖(θ : F)‖; rw [hθ]; norm_num)]
    refine congrArg f (Prod.ext (congrArg h (Subtype.ext ?_)) (Subtype.ext ?_))
    · show ‖(θ : F)‖⁻¹ • (θ : F) = θ
      rw [hθ, inv_one, one_smul]
    · show 2 * ‖(θ : F)‖ - 1 = 1
      rw [hθ]; norm_num

/-- Two balls with one rim make a sphere of one dimension more. -/
theorem nonempty_homeomorph_sphere_of_balls {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
    (hd : Module.finrank ℝ E = Module.finrank ℝ F + 1) (h₁ : IsBallWith F K A)
    (h₂ : IsBallWith F L A) (hu : K ∪ L = univ) (hi : K ∩ L = A) :
    Nonempty (X ≃ₜ sphere (0 : E) 1) := by
  obtain ⟨v, hv⟩ := exists_norm_eq E zero_le_one
  have chart : ∀ {K L : Set X}, IsBallWith F K A → K ∩ L = A →
      ∃ a : K ≃ₜ closedBall (0 : F) 1, ∀ x : K, (x : X) ∈ L ↔ ‖(a x : F)‖ = 1 := by
    intro K L ⟨b, hb, hK, hA⟩ hKL
    let a := (hb.toHomeomorph.trans (Homeomorph.setCongr hK)).symm
    refine ⟨a, fun x => ?_⟩
    have hx : b (a x) = x := congrArg Subtype.val (a.symm_apply_apply x)
    rw [show (x : X) ∈ L ↔ (x : X) ∈ K ∩ L from ⟨fun h => ⟨x.2, h⟩, And.right⟩, hKL, ← hA]
    constructor
    · rintro ⟨θ, hθ⟩
      rw [← hb.injective (hθ.trans hx.symm)]
      exact mem_sphere_zero_iff_norm.1 θ.2
    · exact fun h => ⟨⟨a x, mem_sphere_zero_iff_norm.2 h⟩, hx⟩
  obtain ⟨a₁, ha₁⟩ := chart h₁ hi
  obtain ⟨a₂, ha₂⟩ := chart h₂ ((inter_comm L K).trans hi)
  obtain ⟨G, -, -⟩ := exists_homeomorph_sphere_of_ballGluing hd v hv hu a₁ ha₁ a₂ ha₂
  exact ⟨G⟩

end Ball

/-- The band between two graphs in a product chart is a product region. -/
theorem isProductBetween_band [CompactSpace S] [T2Space X] {c : S × ℝ → X} (hc : Continuous c)
    (hcinj : Function.Injective c) {u w : S → ℝ} (hu : Continuous u) (hw : Continuous w)
    (huw : ∀ θ, u θ < w θ) :
    IsProductBetween S (c '' {q | q.2 ∈ Icc (u q.1) (w q.1)}) (range fun θ => c (θ, u θ))
      (range fun θ => c (θ, w θ)) := by
  let e : S × Icc (0 : ℝ) 1 → X := fun q => c (q.1, u q.1 + (q.2 : ℝ) * (w q.1 - u q.1))
  have he : Continuous e := hc.comp (continuous_fst.prodMk ((hu.comp continuous_fst).add
    ((continuous_subtype_val.comp continuous_snd).mul
      ((hw.comp continuous_fst).sub (hu.comp continuous_fst)))))
  have heinj : Function.Injective e := fun q q' h => by
    have h' := hcinj h
    have e₁ : q.1 = q'.1 := (congrArg (fun z : S × ℝ => z.1) h' :)
    have e₂ : u q.1 + (q.2 : ℝ) * (w q.1 - u q.1) = u q'.1 + (q'.2 : ℝ) * (w q'.1 - u q'.1) :=
      (congrArg (fun z : S × ℝ => z.2) h' :)
    rw [← e₁] at e₂
    refine Prod.ext e₁ (Subtype.ext ?_)
    exact mul_right_cancel₀ (sub_pos.2 (huw q.1)).ne' (by linarith)
  refine ⟨e, (he.isClosedEmbedding heinj).isEmbedding, ?_, ?_, ?_⟩
  · refine subset_antisymm ?_ ?_
    · rintro _ ⟨⟨θ, t⟩, rfl⟩
      have h0 : 0 < w θ - u θ := sub_pos.2 (huw θ)
      refine ⟨_, ⟨?_, ?_⟩, rfl⟩
      · show u θ ≤ u θ + (t : ℝ) * (w θ - u θ)
        nlinarith [t.2.1]
      · show u θ + (t : ℝ) * (w θ - u θ) ≤ w θ
        nlinarith [t.2.2]
    · rintro _ ⟨⟨θ, s⟩, ⟨hs₁, hs₂⟩, rfl⟩
      have h0 : 0 < w θ - u θ := sub_pos.2 (huw θ)
      simp only at hs₁ hs₂
      refine ⟨(θ, ⟨(s - u θ) / (w θ - u θ), div_nonneg (by linarith) h0.le,
        (div_le_one h0).2 (by linarith)⟩), ?_⟩
      show c (θ, _) = c (θ, s)
      refine congrArg c (Prod.ext rfl ?_)
      show u θ + (s - u θ) / (w θ - u θ) * (w θ - u θ) = s
      rw [div_mul_cancel₀ _ h0.ne']; ring
  · refine congrArg range (funext fun θ => congrArg c (Prod.ext rfl ?_))
    show u θ + 0 * _ = u θ
    simp
  · refine congrArg range (funext fun θ => congrArg c (Prod.ext rfl ?_))
    show u θ + 1 * (w θ - u θ) = w θ
    ring

end NecksCaps

end
