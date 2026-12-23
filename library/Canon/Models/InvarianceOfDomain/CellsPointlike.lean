import Canon.Models.InvarianceOfDomain.Header

open Set Metric LocalHomologyPairs

namespace InvarianceOfDomain

/-- The limit lemma: for closed sets `D 0 ⊇ D 1 ⊇ ⋯`, a class of `LH(D 0)` that restricts to `0` on
`⋂ₘ D m` already restricts to `0` on some `D m`. -/
theorem exists_restrict_eq_zero_of_iInter {R : Type} [CommRing R] {M : Type} [TopologicalSpace M]
    {D : ℕ → Set M} (hD : ∀ m, IsClosed (D m)) (hanti : Antitone D) (i : ℕ)
    (β : LH R M (D 0) i) (hβ : restrict R (iInter_subset D 0) i β = 0) :
    ∃ m, restrict R (hanti (Nat.zero_le m)) i β = 0 := by
  have hU : ∀ m, IsOpen ((D m)ᶜ : Set (TopCat.of M)) := fun m => (hD m).isOpen_compl
  have hd : Directed (· ⊆ ·) (fun m => ((D m)ᶜ : Set (TopCat.of M))) :=
    fun a b => ⟨max a b, compl_subset_compl.2 (hanti (le_max_left a b)),
      compl_subset_compl.2 (hanti (le_max_right a b))⟩
  have hUV : ∀ m, ((D m)ᶜ : Set (TopCat.of M)) ⊆ (⋂ m, D m)ᶜ :=
    fun m => compl_subset_compl.2 (iInter_subset D m)
  have hV : ((⋂ m, D m)ᶜ : Set (TopCat.of M)) ⊆ ⋃ m, (D m)ᶜ := by
    rw [compl_iInter]
  obtain ⟨k, _, hk⟩ := LocalHomologyLimit.exists_singularHomologyMap_eq_zero R
    (X := TopCat.of M) (fun m => ((D m)ᶜ : Set (TopCat.of M))) _ hU hd hUV hV i 0 β hβ
  exact ⟨k, hk⟩

variable {R : Type} [CommRing R] {M : Type} [TopologicalSpace M]

/-- Gluing across `K₁ ∩ K₂` (relative Mayer–Vietoris): if `LH(B) → LH(x₀)` is bijective,
`LH_{i+1}(K₁ ∩ K₂) → LH_{i+1}(x₀)` is injective, and `α ∈ LH_i(K₁ ∪ K₂)` agrees on each `Kⱼ` with
the restriction of `γⱼ ∈ LH_i(B)`, then `α` is the restriction of `γ₁`. -/
theorem exists_restrict_eq_union {B K₁ K₂ : Set M} (hK₁ : IsClosed K₁) (hK₂ : IsClosed K₂)
    (h₁ : K₁ ⊆ B) (h₂ : K₂ ⊆ B) {x₀ : M} (hx₀ : x₀ ∈ K₁ ∩ K₂) (i : ℕ)
    (hB : ∀ j, Function.Bijective (restrict R (singleton_subset_iff.2 (h₁ hx₀.1)) j))
    (hC : Function.Injective (restrict R (singleton_subset_iff.2 hx₀) (i + 1)))
    (α : LH R M (K₁ ∪ K₂) i) (γ₁ γ₂ : LH R M B i)
    (hα₁ : restrict R subset_union_left i α = restrict R h₁ i γ₁)
    (hα₂ : restrict R subset_union_right i α = restrict R h₂ i γ₂) :
    α = restrict R (union_subset h₁ h₂) i γ₁ := by
  have hx₁ : {x₀} ⊆ K₁ := singleton_subset_iff.2 hx₀.1
  have hx₂ : {x₀} ⊆ K₂ := singleton_subset_iff.2 hx₀.2
  have hγ : γ₁ = γ₂ := by
    apply (hB i).1
    have e₁ := congrArg (restrict R hx₁ i) hα₁
    have e₂ := congrArg (restrict R hx₂ i) hα₂
    rw [restrict_comp, restrict_comp] at e₁ e₂
    exact e₁.symm.trans e₂
  subst hγ
  set β := α - restrict R (union_subset h₁ h₂) i γ₁
  have hβ : relDiff R K₁ K₂ i β = 0 := by
    refine Prod.ext ?_ ?_
    · show restrict R subset_union_left i β = 0
      simp only [β, map_sub, restrict_comp, hα₁, sub_self]
    · show restrict R subset_union_right i β = 0
      simp only [β, map_sub, restrict_comp, hα₂, sub_self]
  obtain ⟨c, hc⟩ := ((relMV_exact_union R hK₁ hK₂ i) β).1 hβ
  obtain ⟨γ', hγ'⟩ := (hB (i + 1)).2 (restrict R (singleton_subset_iff.2 hx₀) (i + 1) c)
  have hcγ : c = restrict R (inter_subset_left.trans h₁) (i + 1) γ' := by
    apply hC
    rw [restrict_comp, hγ']
  have hsum : relSum R K₁ K₂ (i + 1) (restrict R h₁ (i + 1) γ', 0) = c := by
    simp only [relSum, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.fst_apply,
      LinearMap.snd_apply, map_zero, sub_zero, restrict_comp, hcγ]
  have h0 : relδ R hK₁ hK₂ i c = 0 :=
    ((relMV_exact_inter R hK₁ hK₂ i) c).2 ⟨_, hsum⟩
  exact sub_eq_zero.1 (hc ▸ h0 : β = 0)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A closed ball is pointlike: `LH(B̄(x₀, ρ)) → LH(x)` is bijective for `x` in the ball. -/
theorem ball_bijective {x₀ x : E} {ρ : ℝ} (hx : x ∈ closedBall x₀ ρ) (i : ℕ) :
    Function.Bijective (restrict ℤ (singleton_subset_iff.2 hx) i) :=
  ConvexUnionLocalHomology.bijective_restrict_of_convex ℤ (convex_closedBall x₀ ρ)
    (isCompact_closedBall x₀ ρ) hx i

/-- Good ⇒ pointlike. -/
theorem isPointlike_of_good {K : Set E} {x₀ : E} {ρ : ℝ} (hKB : K ⊆ closedBall x₀ ρ)
    (hgood : ∀ i (α : LH ℤ E K i), ∃ γ, α = restrict ℤ hKB i γ) : IsPointlike K := by
  intro x hx i
  refine ⟨(injective_iff_map_eq_zero _).2 fun α hα => ?_, fun β => ?_⟩
  · obtain ⟨γ, rfl⟩ := hgood i α
    rw [restrict_comp] at hα
    have : γ = 0 := (ball_bijective (hKB hx) i).1 (hα.trans (map_zero _).symm)
    rw [this, map_zero]
  · obtain ⟨γ, hγ⟩ := (ball_bijective (hKB hx) i).2 β
    exact ⟨restrict ℤ hKB i γ, by rw [restrict_comp]; exact hγ⟩

/-- Pointlike ⇒ good. -/
theorem good_of_isPointlike {K : Set E} {x₀ : E} {ρ : ℝ} (hKB : K ⊆ closedBall x₀ ρ)
    (hK : IsPointlike K) (hne : K.Nonempty) (i : ℕ) (α : LH ℤ E K i) :
    ∃ γ, α = restrict ℤ hKB i γ := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨γ, hγ⟩ := (ball_bijective (hKB hx) i).2 (restrict ℤ (singleton_subset_iff.2 hx) i α)
  refine ⟨γ, (hK x hx i).1 ?_⟩
  rw [restrict_comp]
  exact hγ.symm

/-- Lebesgue-number gluing on `[0, 1]`: a relation `G` on subintervals that glues along a common
endpoint and holds for all short subintervals near each point holds for `[0, 1]`. -/
theorem good_of_local_glue (G : ℝ → ℝ → Prop)
    (glue : ∀ a c b, 0 ≤ a → a ≤ c → c ≤ b → b ≤ 1 → G a c → G c b → G a b)
    (loc : ∀ p ∈ Icc (0 : ℝ) 1, ∃ ε > 0, ∀ a b, 0 ≤ a → a ≤ b → b ≤ 1 →
      p - ε < a → b < p + ε → G a b) : G 0 1 := by
  choose! ε hε hG using loc
  obtain ⟨δ, hδ, hcov⟩ := lebesgue_number_lemma_of_metric (c := fun p : Icc (0 : ℝ) 1 =>
    ball (p : ℝ) (ε p)) isCompact_Icc (fun _ => isOpen_ball) (fun x hx =>
      mem_iUnion.2 ⟨⟨x, hx⟩, mem_ball_self (hε x hx)⟩)
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
  have hNpos : (0 : ℝ) < N := lt_trans (by positivity) hN
  have hstep : (1 : ℝ) / N < δ := by
    rw [div_lt_iff₀ hNpos]; rw [div_lt_iff₀ hδ] at hN; linarith
  have hpiece : ∀ j : ℕ, j < N → G (j / N) ((j + 1) / N) := by
    intro j hj
    have hj' : (j : ℝ) + 1 ≤ N := by exact_mod_cast hj
    have h0 : (0 : ℝ) ≤ j / N := by positivity
    have h1 : (j : ℝ) / N ≤ 1 := by
      rw [div_le_one hNpos]; linarith
    obtain ⟨⟨p, hp⟩, hball⟩ := hcov ((j : ℝ) / N) ⟨h0, h1⟩
    have hmem : ∀ y : ℝ, (j : ℝ) / N ≤ y → y ≤ ((j : ℝ) + 1) / N → y ∈ ball (p : ℝ) (ε p) := by
      intro y hy1 hy2
      apply hball
      rw [mem_ball, Real.dist_eq, abs_lt]
      have : ((j : ℝ) + 1) / N - j / N = 1 / N := by ring
      constructor <;> linarith
    have ha := hmem ((j : ℝ) / N) le_rfl (by gcongr; linarith)
    have hb := hmem (((j : ℝ) + 1) / N) (by gcongr; linarith) le_rfl
    rw [mem_ball, Real.dist_eq, abs_lt] at ha hb
    refine hG p hp _ _ h0 (by gcongr; linarith) ?_ (by linarith) (by linarith)
    rw [div_le_one hNpos]; exact hj'
  have hall : ∀ j : ℕ, j ≤ N → G 0 (j / N) := by
    intro j
    induction j with
    | zero =>
      intro _
      simpa only [CharP.cast_eq_zero, zero_div] using
        hG 0 ⟨le_rfl, zero_le_one⟩ 0 0 le_rfl le_rfl zero_le_one
        (by linarith [hε 0 ⟨le_rfl, zero_le_one⟩]) (by linarith [hε 0 ⟨le_rfl, zero_le_one⟩])
    | succ j ih =>
      intro hj
      have hj' : j < N := hj
      have hjle : (j : ℝ) + 1 ≤ N := by exact_mod_cast hj
      push_cast
      exact glue 0 (j / N) ((j + 1) / N) le_rfl (by positivity) (by gcongr; linarith)
        (by rw [div_le_one hNpos]; exact hjle) (ih hj'.le) (hpiece j hj')
  simpa only [ne_eq, hNpos.ne', not_false_eq_true, div_self] using hall N le_rfl

/-- The slab `Iᵏ × [a, b]` of `I^{k+1}`: the last coordinate lies in `[a, b]`. -/
def slab (k : ℕ) (a b : ℝ) : Set (Fin (k + 1) → ℝ) :=
  Icc 0 1 ∩ {u | a ≤ u (Fin.last k) ∧ u (Fin.last k) ≤ b}

/-- Slabs lie in the cube. -/
theorem slab_subset (k : ℕ) (a b : ℝ) : slab k a b ⊆ Icc 0 1 := inter_subset_left

/-- The slab over `[0, 1]` is the whole cube. -/
theorem slab_zero_one (k : ℕ) : slab k 0 1 = Icc 0 1 :=
  Subset.antisymm inter_subset_left fun _ hu => ⟨hu, hu.1 (Fin.last k), hu.2 (Fin.last k)⟩

/-- Slabs grow with their interval. -/
theorem slab_mono (k : ℕ) {a b a' b' : ℝ} (ha : a' ≤ a) (hb : b ≤ b') :
    slab k a b ⊆ slab k a' b' :=
  fun _ hu => ⟨hu.1, ha.trans hu.2.1, hu.2.2.trans hb⟩

/-- The slab over `[a, b]` lies in the union of the slabs over `[a, c]` and `[c, b]`. -/
theorem slab_subset_union (k : ℕ) (a c b : ℝ) : slab k a b ⊆ slab k a c ∪ slab k c b := by
  intro u hu
  rcases le_total (u (Fin.last k)) c with h | h
  · exact Or.inl ⟨hu.1, hu.2.1, h⟩
  · exact Or.inr ⟨hu.1, h, hu.2.2⟩

/-- For `a ≤ c ≤ b`, the slabs over `[a, c]` and `[c, b]` meet in the slice over `c`. -/
theorem slab_inter (k : ℕ) {a c b : ℝ} (hac : a ≤ c) (hcb : c ≤ b) :
    slab k a c ∩ slab k c b = slab k c c := by
  ext u
  exact ⟨fun ⟨h₁, h₂⟩ => ⟨h₁.1, h₂.2.1, h₁.2.2⟩,
    fun h => ⟨⟨h.1, hac.trans h.2.1, h.2.2⟩, ⟨h.1, h.2.1, h.2.2.trans hcb⟩⟩⟩

/-- The slice of the cube at last coordinate `c` is the image of `Iᵏ` under `v ↦ (v, c)`. -/
theorem image_snoc_Icc (k : ℕ) {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) :
    (fun v : Fin k → ℝ => (Fin.snoc v c : Fin (k + 1) → ℝ)) '' Icc 0 1 = slab k c c := by
  ext u
  constructor
  · rintro ⟨v, hv, rfl⟩
    refine ⟨⟨fun i => ?_, fun i => ?_⟩,
      by simp only [Fin.snoc_last, Std.le_refl], by simp only [Fin.snoc_last, Std.le_refl]⟩
    · refine Fin.lastCases ?_ (fun j => ?_) i
      · simpa only [Pi.zero_apply, Fin.snoc_last] using hc.1
      · simpa only [Pi.zero_apply, Fin.snoc_castSucc] using hv.1 j
    · refine Fin.lastCases ?_ (fun j => ?_) i
      · simpa only [Fin.snoc_last, Pi.one_apply] using hc.2
      · simpa only [Fin.snoc_castSucc, Pi.one_apply] using hv.2 j
  · rintro ⟨hu, h1, h2⟩
    refine ⟨Fin.init u, ⟨fun j => hu.1 j.castSucc, fun j => hu.2 j.castSucc⟩, ?_⟩
    have : c = u (Fin.last k) := le_antisymm h1 h2
    simp only [this, Fin.snoc_init_self]

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
/-- A slice `h(Iᵏ × {c})` of an embedded `(k+1)`-cell is an embedded `k`-cell. -/
theorem isCell_slice {k : ℕ} {h : (Fin (k + 1) → ℝ) → E} (hc : ContinuousOn h (Icc 0 1))
    (hi : InjOn h (Icc 0 1)) {c : ℝ} (hc01 : c ∈ Icc (0 : ℝ) 1) : IsCell k (h '' slab k c c) := by
  have hs := image_snoc_Icc k hc01
  have hmaps : MapsTo (fun v : Fin k → ℝ => (Fin.snoc v c : Fin (k + 1) → ℝ)) (Icc 0 1) (Icc 0 1) :=
    fun v hv => slab_subset k c c (hs ▸ mem_image_of_mem _ hv)
  have hinj : Function.Injective (fun v : Fin k → ℝ => (Fin.snoc v c : Fin (k + 1) → ℝ)) :=
    fun v w hvw => by simpa only [Fin.init_snoc] using congrArg Fin.init hvw
  have hcs : Continuous (fun v : Fin k → ℝ => (Fin.snoc v c : Fin (k + 1) → ℝ)) :=
    Continuous.finSnoc (A := fun _ => ℝ) (f := fun v : Fin k → ℝ => v) (g := fun _ => c)
      continuous_id continuous_const
  refine ⟨fun v => h (Fin.snoc v c), hc.comp hcs.continuousOn hmaps, hi.comp hinj.injOn hmaps, ?_⟩
  rw [← hs, image_image]

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
/-- A point is pointlike. -/
theorem isPointlike_singleton (y : E) : IsPointlike ({y} : Set E) := by
  intro x hx i
  have hxy : x = y := hx
  subst hxy
  have e : ∀ a, restrict ℤ (singleton_subset_iff.2 hx) i a = a :=
    fun a => LocalHomologyPairs.restrict_id ℤ _ i a
  exact ⟨fun a b hab => by rwa [e, e] at hab, fun a => ⟨a, e a⟩⟩

/-- A point in every slab `[p - 1/(m+1), p + 1/(m+1)]` has last coordinate `p`. -/
theorem iInter_slab_subset (k : ℕ) (p : ℝ) {u : Fin (k + 1) → ℝ}
    (hu : ∀ m : ℕ, u ∈ slab k (p - 1 / (m + 1)) (p + 1 / (m + 1))) : u ∈ slab k p p := by
  refine ⟨(hu 0).1, ?_, ?_⟩
  · by_contra hlt
    push Not at hlt
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt (sub_pos.2 hlt)
    linarith [(hu m).2.1]
  · by_contra hlt
    push Not at hlt
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt (sub_pos.2 hlt)
    linarith [(hu m).2.2]

/-- The induction step of 2B.1(a): if embedded `k`-cells are pointlike, so are embedded
`(k+1)`-cells. -/
theorem isPointlike_step {k : ℕ} (IH : ∀ K : Set E, IsCell k K → IsPointlike K)
    {h : (Fin (k + 1) → ℝ) → E} (hc : ContinuousOn h (Icc 0 1)) (hi : InjOn h (Icc 0 1)) :
    IsPointlike (h '' Icc 0 1) := by
  set K := h '' Icc (0 : Fin (k + 1) → ℝ) 1
  have hKc : IsCompact K := isCompact_Icc.image_of_continuousOn hc
  obtain ⟨ρ, hρ⟩ := hKc.isBounded.subset_closedBall (0 : E)
  set T : ℝ → ℝ → Set E := fun a b => h '' slab k a b with hT
  have hTK : ∀ a b, T a b ⊆ K := fun a b => image_mono (slab_subset k a b)
  have hTc : ∀ a b, IsClosed (T a b) := fun a b =>
    ((isCompact_Icc.inter_right ((isClosed_le continuous_const (continuous_apply _)).inter
      (isClosed_le (continuous_apply _) continuous_const))).image_of_continuousOn
        (hc.mono (slab_subset k a b))).isClosed
  have hTi : ∀ a c b, a ≤ c → c ≤ b → T a c ∩ T c b = T c c := fun a c b h1 h2 => by
    simp only [hT]
    rw [← hi.image_inter (slab_subset k a c) (slab_subset k c b), slab_inter k h1 h2]
  have hTu : ∀ a c b, T a b ⊆ T a c ∪ T c b := fun a c b => by
    simp only [hT]
    rw [← image_union]
    exact image_mono (slab_subset_union k a c b)
  have hTm : ∀ a b a' b', a' ≤ a → b ≤ b' → T a b ⊆ T a' b' :=
    fun a b a' b' ha hb => image_mono (slab_mono k ha hb)
  have hsl : ∀ c ∈ Icc (0 : ℝ) 1, IsPointlike (T c c) := fun c hc01 =>
    IH _ (isCell_slice hc hi hc01)
  have hne : ∀ c ∈ Icc (0 : ℝ) 1, (T c c).Nonempty := fun c hc01 =>
    ((image_snoc_Icc k hc01) ▸ (nonempty_Icc.2 zero_le_one).image _).image h
  refine isPointlike_of_good hρ fun i α => ?_
  let G : ℝ → ℝ → Prop := fun a b =>
    ∃ γ, restrict ℤ (hTK a b) i α = restrict ℤ ((hTK a b).trans hρ) i γ
  have hG : G 0 1 := by
    refine good_of_local_glue G ?_ ?_
    ·
      rintro a c b h0a hac hcb hb1 ⟨γ₁, h₁⟩ ⟨γ₂, h₂⟩
      have hc01 : c ∈ Icc (0 : ℝ) 1 := ⟨h0a.trans hac, hcb.trans hb1⟩
      obtain ⟨x₀, hx₀⟩ := hne c hc01
      have hx₀' : x₀ ∈ T a c ∩ T c b := by rw [hTi a c b hac hcb]; exact hx₀
      have hP : IsPointlike (T a c ∩ T c b) := by rw [hTi a c b hac hcb]; exact hsl c hc01
      have key := exists_restrict_eq_union (hTc a c) (hTc c b) ((hTK a c).trans hρ)
        ((hTK c b).trans hρ) hx₀' i (fun j => ball_bijective (((hTK a c).trans hρ) hx₀'.1) j)
        (hP x₀ hx₀' (i + 1)).1
        (restrict ℤ (union_subset (hTK a c) (hTK c b)) i α) γ₁ γ₂
        (by rw [restrict_comp]; exact h₁) (by rw [restrict_comp]; exact h₂)
      refine ⟨γ₁, ?_⟩
      have e := congrArg (restrict ℤ (hTu a c b) i) key
      rw [restrict_comp, restrict_comp] at e
      exact e
    ·
      intro p hp
      obtain ⟨γ, hγ⟩ := good_of_isPointlike ((hTK p p).trans hρ) (hsl p hp) (hne p hp) i
        (restrict ℤ (hTK p p) i α)
      set D : ℕ → Set E := fun m => T (p - 1 / (m + 1)) (p + 1 / (m + 1))
      have hanti : Antitone D := fun m m' hmm' => by
        have : (1 : ℝ) / (m' + 1) ≤ 1 / (m + 1) :=
          one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hmm')
        exact hTm _ _ _ _ (by linarith) (by linarith)
      have hDS : (⋂ m, D m) ⊆ T p p := by
        intro x hx
        have hx' : ∀ m, x ∈ D m := mem_iInter.1 hx
        obtain ⟨u, hu, rfl⟩ := hx' 0
        refine mem_image_of_mem h (iInter_slab_subset k p fun m => ?_)
        obtain ⟨v, hv, hvu⟩ := hx' m
        rwa [← hi (slab_subset k _ _ hv) (slab_subset k _ _ hu) hvu]
      have hSD : T p p ⊆ D 0 := hTm _ _ _ _ (by norm_num) (by norm_num)
      set β := restrict ℤ (hTK _ _ : D 0 ⊆ K) i α - restrict ℤ ((hTK _ _).trans hρ : D 0 ⊆ _) i γ
      have h1 : restrict ℤ hSD i β = 0 := by
        simp only [β, map_sub, restrict_comp]
        rw [sub_eq_zero]
        exact hγ
      have hβ : restrict ℤ (iInter_subset D 0) i β = 0 := by
        rw [show restrict ℤ (iInter_subset D 0) i β = restrict ℤ hDS i (restrict ℤ hSD i β) from
          (restrict_comp ℤ hDS hSD i β).symm, h1, map_zero]
      obtain ⟨m, hm⟩ := exists_restrict_eq_zero_of_iInter (fun m => hTc _ _) hanti i β hβ
      refine ⟨1 / (m + 1), by positivity, fun a b _ _ _ ha hb => ⟨γ, ?_⟩⟩
      have hsub : T a b ⊆ D m := hTm _ _ _ _ ha.le hb.le
      simp only [β, map_sub, restrict_comp, sub_eq_zero] at hm
      have e := congrArg (restrict ℤ hsub i) hm
      rw [restrict_comp, restrict_comp] at e
      exact e
  obtain ⟨γ, hγ⟩ := hG
  have hK01 : K ⊆ T 0 1 := by simp only [hT, slab_zero_one]; exact subset_rfl
  refine ⟨γ, ?_⟩
  have e := congrArg (restrict ℤ hK01 i) hγ
  rw [restrict_comp, restrict_comp, LocalHomologyPairs.restrict_id] at e
  exact e

/-- **Hatcher Proposition 2B.1(a)** in local homology: every embedded cell in a
finite-dimensional real normed space has the local homology of a point. -/
theorem cellsPointlike : CellsPointlike := by
  intro E _ _ _ k
  induction k with
  | zero =>
    rintro K ⟨h, -, -, rfl⟩
    have : h '' Icc (0 : Fin 0 → ℝ) 1 = {h 0} := by
      ext y
      constructor
      · rintro ⟨v, -, rfl⟩
        rw [Subsingleton.elim v 0]
        rfl
      · rintro rfl
        exact ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
    rw [this]
    exact isPointlike_singleton _
  | succ k ih =>
    rintro K ⟨h, hc, hi, rfl⟩
    exact isPointlike_step ih hc hi

end InvarianceOfDomain
