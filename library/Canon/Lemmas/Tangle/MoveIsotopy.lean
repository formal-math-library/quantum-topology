import Canon.Tangle.DiagramMoves
import Canon.Lemmas.Tangle.DepthIsotopy
import Canon.Lemmas.Tangle.StrandReplacement

/-!
# The three moves do not change the isotopy class of a tangle

Each of the three Reidemeister moves of `Canon.Tangle.DiagramMoves` replaces layered strands over
a rectangle by layered strands with the same end points and the same layers, so the strand
replacement theorem applies: adding a curl, pushing a strand over another one and the triple point
move all lead to a tangle that is fixed-end isotopic to the original one, up to the
parametrisation of the result.
-/

open Set

namespace TangleB

variable {a c : ℕ}

/-- Where the diagram of a tangle has no crossings in a rectangle, two points of the tangle over
the same point of the rectangle coincide. -/
theorem eq_of_proj_eq_of_disjoint_crossings {T : TangleB a c} {p q : ℝ × ℝ}
    (h : Disjoint T.crossings (rect p q)) {x y : ℝ × ℝ × ℝ} (hx : x ∈ T.carrier)
    (hy : y ∈ T.carrier) (hxr : proj x ∈ rect p q) (hxy : proj x = proj y) : x = y := by
  by_contra hne
  exact disjoint_left.1 h ⟨x, hx, y, hy, hne, rfl, hxy.symm⟩ hxr

/-- If `A` crosses `B` exactly once in the projection, passing over it, then a point of `A` and a
point of `B` over the same point of the plane are in this order of depth. -/
theorem CrossOnceAt.depth_lt {A B : Set (ℝ × ℝ × ℝ)} {p q : ℝ × ℝ × ℝ}
    (h : CrossOnceAt A B p q) {x y : ℝ × ℝ × ℝ} (hx : x ∈ A) (hy : y ∈ B)
    (hxy : proj x = proj y) : x.2.1 < y.2.1 := by
  obtain ⟨rfl, rfl⟩ := h.2.2.2 x hx y hy hxy
  exact h.2.2.1.2

/-- Adding a curl does not change the tangle up to isotopy: the result is the image of a tangle
that is fixed-end isotopic to the original one.  The old strand has no two points over one point
of the plane.  On the new strand the only such pair lies over the crossing, because a generic
projection has no triple points, and the strand is layered by its parameter, increasing or
decreasing according to which of the two points is in front. -/
theorem AddsCurl.exists_fixedEndIsotopic {positive : Bool} {T T' : TangleB a c}
    (h : AddsCurl positive T T') :
    ∃ T'' : TangleB a c, T''.carrier = T'.carrier ∧ T.FixedEndIsotopic T'' := by
  obtain ⟨p, q, hA, α, α', hα, hα', h0, h1, hT, hT', hcr, x, hx, -⟩ := h
  have hmem : ∀ s ∈ Icc (0 : ℝ) 1, α s ∈ T.carrier ∧ proj (α s) ∈ rect p q := fun s hs =>
    hT.symm.subset (mem_image_of_mem α hs)
  have hmem' : ∀ s ∈ Icc (0 : ℝ) 1, α' s ∈ T'.carrier ∧ proj (α' s) ∈ rect p q := fun s hs =>
    hT'.symm.subset (mem_image_of_mem α' hs)
  -- the two points of the new strand over the crossing
  obtain ⟨u₁, hu₁, u₂, hu₂, hlt, hne, hp₁, hp₂⟩ : ∃ u₁ ∈ Icc (0 : ℝ) 1, ∃ u₂ ∈ Icc (0 : ℝ) 1,
      u₁ < u₂ ∧ α' u₁ ≠ α' u₂ ∧ proj (α' u₁) = x ∧ proj (α' u₂) = x := by
    have hx' : x ∈ T'.crossings ∩ rect p q := by rw [hx]; exact mem_singleton x
    obtain ⟨⟨y₁, hy₁, y₂, hy₂, hne, hp₁, hp₂⟩, hxr⟩ := hx'
    obtain ⟨u₁, hu₁, rfl⟩ : y₁ ∈ α' '' Icc 0 1 := hT'.subset ⟨hy₁, by simpa [hp₁] using hxr⟩
    obtain ⟨u₂, hu₂, rfl⟩ : y₂ ∈ α' '' Icc 0 1 := hT'.subset ⟨hy₂, by simpa [hp₂] using hxr⟩
    rcases lt_trichotomy u₁ u₂ with hlt | heq | hlt
    · exact ⟨u₁, hu₁, u₂, hu₂, hlt, hne, hp₁, hp₂⟩
    · exact absurd (by rw [heq]) hne
    · exact ⟨u₂, hu₂, u₁, hu₁, hlt, hne.symm, hp₂, hp₁⟩
  -- every pair of distinct points of the new strand over one point of the plane is this pair
  have hpair : ∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1, proj (α' s) = proj (α' s') →
      α' s ≠ α' s' → (s = u₁ ∧ s' = u₂) ∨ (s = u₂ ∧ s' = u₁) := by
    intro s hs s' hs' hpr hss
    have hsx : proj (α' s) = x := by
      have : proj (α' s) ∈ T'.crossings ∩ rect p q :=
        ⟨⟨α' s, (hmem' s hs).1, α' s', (hmem' s' hs').1, hss, rfl, hpr.symm⟩, (hmem' s hs).2⟩
      rw [hx] at this
      exact this
    have key : ∀ t ∈ Icc (0 : ℝ) 1, proj (α' t) = x → t = u₁ ∨ t = u₂ := by
      intro t ht htx
      rcases hA.2.2.2.1.2.2 (α' t) (hmem' t ht).1 (α' u₁) (hmem' u₁ hu₁).1 (α' u₂)
        (hmem' u₂ hu₂).1 (htx.trans hp₁.symm) (hp₁.trans hp₂.symm) with h | h | h
      · exact Or.inl (hα'.2.1 ht hu₁ h)
      · exact absurd h hne
      · exact Or.inr (hα'.2.1 ht hu₂ h)
    rcases key s hs hsx with rfl | rfl <;> rcases key s' hs' (hpr ▸ hsx) with rfl | rfl
    · exact absurd rfl hss
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
    · exact absurd rfl hss
  have hdepth : (α' u₁).2.1 ≠ (α' u₂).2.1 := fun h =>
    hne (eq_of_proj_eq_of_depth_eq (hp₁.trans hp₂.symm) h)
  refine exists_fixedEndIsotopic_of_strands hA (k := 1) (α := fun _ => α) (α' := fun _ => α')
    (fun _ => hα) (fun _ => hα') (fun _ => h0) (fun _ => h1) (by rw [hT, iUnion_const])
    (by rw [hT', iUnion_const]) (fun j l hjl => absurd (Subsingleton.elim j l) hjl)
    (fun j l hjl => absurd (Subsingleton.elim j l) hjl) (fun _ => 0)
    (fun _ => if (α' u₁).2.1 < (α' u₂).2.1 then 1 else -1) (fun _ => by norm_num)
    (fun j l hjl => absurd (Subsingleton.elim j l) hjl) (fun _ => ?_) ?_ ?_
  · split_ifs
    · exact Or.inl rfl
    · exact Or.inr rfl
  · intro j l s hs s' hs' hpr hss
    exact absurd (eq_of_proj_eq_of_disjoint_crossings hcr (hmem s hs).1 (hmem s' hs').1
      (hmem s hs).2 hpr) hss
  · intro j l s hs s' hs' hpr hss
    simp only [lt_self_iff_false, false_or, Subsingleton.elim j l, true_and]
    rcases hpair s hs s' hs' hpr hss with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · split_ifs with hd
      · simpa [hd] using hlt
      · simp only [hd, false_iff, not_lt]
        linarith
    · split_ifs with hd
      · simp only [one_mul, not_lt.2 hd.le, not_lt.2 hlt.le]
      · have hd' : (α' s).2.1 < (α' s').2.1 := lt_of_le_of_ne (not_lt.1 hd) (Ne.symm hdepth)
        simp only [hd', true_iff]
        linarith

/-- Pushing one strand over another does not change the tangle up to isotopy: the result is the
image of a tangle that is fixed-end isotopic to the original one.  The old strands have no two
points over one point of the plane.  Over each crossing of the new strands lie a point of the
first and, behind it, a point of the second, and nothing else, because a generic projection has
no triple points; so the first strand lies in a layer in front of the second. -/
theorem AddsBigon.exists_fixedEndIsotopic {T T' : TangleB a c} (h : AddsBigon T T') :
    ∃ T'' : TangleB a c, T''.carrier = T'.carrier ∧ T.FixedEndIsotopic T'' := by
  obtain ⟨p, q, hA, α, β, α', β', hα, hβ, hα', hβ', hα0, hα1, hβ0, hβ1, hT, hT', hd, hd', hcr,
    c₁, c₂, -, hc, hover⟩ := h
  have hT2 : T.carrier ∩ proj ⁻¹' rect p q = ⋃ j, ![α, β] j '' Icc 0 1 := by
    rw [hT]
    ext x
    simp [Fin.exists_fin_two]
  have hT2' : T'.carrier ∩ proj ⁻¹' rect p q = ⋃ j, ![α', β'] j '' Icc 0 1 := by
    rw [hT']
    ext x
    simp [Fin.exists_fin_two]
  have hmem : ∀ j, ∀ s ∈ Icc (0 : ℝ) 1,
      ![α, β] j s ∈ T.carrier ∧ proj (![α, β] j s) ∈ rect p q := fun j s hs =>
    hT2.symm.subset (mem_iUnion.2 ⟨j, mem_image_of_mem _ hs⟩)
  have hmem' : ∀ j, ∀ s ∈ Icc (0 : ℝ) 1,
      ![α', β'] j s ∈ T'.carrier ∧ proj (![α', β'] j s) ∈ rect p q := fun j s hs =>
    hT2'.symm.subset (mem_iUnion.2 ⟨j, mem_image_of_mem _ hs⟩)
  refine exists_fixedEndIsotopic_of_strands hA (k := 2) (α := ![α, β]) (α' := ![α', β'])
    ?_ ?_ ?_ ?_ hT2 hT2' ?_ ?_ ![-1 / 4, 1 / 4] (fun _ => 1) ?_ ?_ (fun _ => Or.inl rfl) ?_ ?_
  · intro j; fin_cases j <;> assumption
  · intro j; fin_cases j <;> assumption
  · intro j; fin_cases j <;> assumption
  · intro j; fin_cases j <;> assumption
  · intro j l hjl
    fin_cases j <;> fin_cases l <;> first | exact absurd rfl hjl | exact hd | exact hd.symm
  · intro j l hjl
    fin_cases j <;> fin_cases l <;> first | exact absurd rfl hjl | exact hd' | exact hd'.symm
  · intro j; fin_cases j <;> norm_num [abs_le]
  · intro j l hjl
    fin_cases j <;> fin_cases l <;> first | exact absurd rfl hjl | (simp; norm_num)
  · intro j l s hs s' hs' hpr hss
    exact absurd (eq_of_proj_eq_of_disjoint_crossings hcr (hmem j s hs).1 (hmem l s' hs').1
      (hmem j s hs).2 hpr) hss
  · intro j l s hs s' hs' hpr hss
    obtain ⟨x, hx, y, hy, hxc, hxy⟩ := hover (proj (![α', β'] j s))
      ⟨⟨_, (hmem' j s hs).1, _, (hmem' l s' hs').1, hss, rfl, hpr.symm⟩, (hmem' j s hs).2⟩
    have hxy' : x ≠ y := fun h => lt_irrefl _ (h ▸ hxy.2)
    have hxr : proj x ∈ rect p q := hxc ▸ (hmem' j s hs).2
    have hxT : x ∈ T'.carrier := (hT'.symm.subset (Or.inl hx)).1
    have hyT : y ∈ T'.carrier := (hT'.symm.subset (Or.inr hy)).1
    have key : ∀ z ∈ T'.carrier, proj z = proj x → z = x ∨ z = y := by
      intro z hz hzx
      rcases hA.2.2.2.1.2.2 z hz x hxT y hyT hzx hxy.1 with h | h | h
      · exact Or.inl h
      · exact absurd h hxy'
      · exact Or.inr h
    have hαβ : ∀ z, z ∈ α' '' Icc 0 1 → z ∈ β' '' Icc 0 1 → False := fun z hz hz' =>
      disjoint_left.1 hd' hz hz'
    have hj : ∀ (i : Fin 2) (t : ℝ), t ∈ Icc (0 : ℝ) 1 → ![α', β'] i t = x → i = 0 := by
      intro i t ht h
      fin_cases i
      · rfl
      · exact (hαβ x hx ⟨t, ht, h⟩).elim
    have hl : ∀ (i : Fin 2) (t : ℝ), t ∈ Icc (0 : ℝ) 1 → ![α', β'] i t = y → i = 1 := by
      intro i t ht h
      fin_cases i
      · exact (hαβ y ⟨t, ht, h⟩ hy).elim
      · rfl
    rcases key _ (hmem' j s hs).1 hxc.symm with h₁ | h₁ <;>
      rcases key _ (hmem' l s' hs').1 (hpr.symm.trans hxc.symm) with h₂ | h₂
    · exact absurd (h₁.trans h₂.symm) hss
    · obtain rfl := hj j s hs h₁
      obtain rfl := hl l s' hs' h₂
      rw [h₁, h₂]
      simp only [hxy.2, true_iff]
      left
      norm_num
    · obtain rfl := hl j s hs h₁
      obtain rfl := hj l s' hs' h₂
      rw [h₁, h₂]
      simp only [not_lt.2 hxy.2.le, false_iff]
      norm_num
    · exact absurd (h₁.trans h₂.symm) hss

/-- Three strands without self-crossings in the projection, of which each passes over the later
ones exactly once, are layered by the ranks `-1/2`, `0` and `1/2`. -/
theorem depth_lt_iff_of_crossOnceAt {α β γ : ℝ → ℝ × ℝ × ℝ}
    (iα : InjOn (proj ∘ α) (Icc 0 1)) (iβ : InjOn (proj ∘ β) (Icc 0 1))
    (iγ : InjOn (proj ∘ γ) (Icc 0 1)) {x₁ y₁ x₂ y₂ x₃ y₃ : ℝ × ℝ × ℝ}
    (hαβ : CrossOnceAt (α '' Icc 0 1) (β '' Icc 0 1) x₁ y₁)
    (hαγ : CrossOnceAt (α '' Icc 0 1) (γ '' Icc 0 1) x₂ y₂)
    (hβγ : CrossOnceAt (β '' Icc 0 1) (γ '' Icc 0 1) x₃ y₃) (j l : Fin 3) {s s' : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (hs' : s' ∈ Icc (0 : ℝ) 1)
    (hpr : proj (![α, β, γ] j s) = proj (![α, β, γ] l s'))
    (hne : ![α, β, γ] j s ≠ ![α, β, γ] l s') :
    (![α, β, γ] j s).2.1 < (![α, β, γ] l s').2.1 ↔
      (![-1 / 2, 0, 1 / 2] j : ℝ) < ![-1 / 2, 0, 1 / 2] l ∨ (j = l ∧ 1 * s < 1 * s') := by
  have hm : ∀ (δ : ℝ → ℝ × ℝ × ℝ) (t : ℝ), t ∈ Icc (0 : ℝ) 1 → δ t ∈ δ '' Icc 0 1 :=
    fun δ t ht => mem_image_of_mem δ ht
  fin_cases j <;> fin_cases l
  · exact absurd (congrArg α (iα hs hs' hpr)) hne
  · exact iff_of_true (hαβ.depth_lt (hm α s hs) (hm β s' hs') hpr) (Or.inl (by norm_num))
  · exact iff_of_true (hαγ.depth_lt (hm α s hs) (hm γ s' hs') hpr) (Or.inl (by norm_num))
  · exact iff_of_false (not_lt.2 (hαβ.depth_lt (hm α s' hs') (hm β s hs) hpr.symm).le)
      (by norm_num)
  · exact absurd (congrArg β (iβ hs hs' hpr)) hne
  · exact iff_of_true (hβγ.depth_lt (hm β s hs) (hm γ s' hs') hpr) (Or.inl (by norm_num))
  · exact iff_of_false (not_lt.2 (hαγ.depth_lt (hm α s' hs') (hm γ s hs) hpr.symm).le)
      (by norm_num)
  · exact iff_of_false (not_lt.2 (hβγ.depth_lt (hm β s' hs') (hm γ s hs) hpr.symm).le)
      (by norm_num)
  · exact absurd (congrArg γ (iγ hs hs' hpr)) hne

/-- The triple point move does not change the tangle up to isotopy: the result is the image of
a tangle that is fixed-end isotopic to the original one.  Before and after the move the three
strands lie in three layers, the first in front of the second and the second in front of the
third. -/
theorem IsTriplePointMove.exists_fixedEndIsotopic {T T' : TangleB a c}
    (h : IsTriplePointMove T T') :
    ∃ T'' : TangleB a c, T''.carrier = T'.carrier ∧ T.FixedEndIsotopic T'' := by
  obtain ⟨p, q, hA, α, β, γ, α', β', γ', hα, hβ, hγ, hα', hβ', hγ', hα0, hα1, hβ0, hβ1, hγ0,
    hγ1, hT, hT', iα, iβ, iγ, iα', iβ', iγ', s, -, u, -, s', -, u', -, q₁, q₂, q₃, r₃, q₁', q₂',
    q₃', r₃', hαβ, hαγ, hβγ, hαβ', hαγ', hβγ', -⟩ := h
  have dj : ∀ {A B : Set (ℝ × ℝ × ℝ)} {x y : ℝ × ℝ × ℝ}, CrossOnceAt A B x y → Disjoint A B :=
    fun hc => disjoint_left.2 fun z hzA hzB => lt_irrefl _ (hc.depth_lt hzA hzB rfl)
  refine exists_fixedEndIsotopic_of_strands hA (k := 3) (α := ![α, β, γ]) (α' := ![α', β', γ'])
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ![-1 / 2, 0, 1 / 2] (fun _ => 1) ?_ ?_ (fun _ => Or.inl rfl)
    (fun j l s hs s' hs' => depth_lt_iff_of_crossOnceAt iα iβ iγ hαβ hαγ hβγ j l hs hs')
    (fun j l s hs s' hs' => depth_lt_iff_of_crossOnceAt iα' iβ' iγ' hαβ' hαγ' hβγ' j l hs hs')
  · intro j; fin_cases j <;> assumption
  · intro j; fin_cases j <;> assumption
  · intro j; fin_cases j <;> assumption
  · intro j; fin_cases j <;> assumption
  · rw [hT]
    ext x
    simp [Fin.exists_fin_succ, or_assoc]
  · rw [hT']
    ext x
    simp [Fin.exists_fin_succ, or_assoc]
  · intro j l hjl
    fin_cases j <;> fin_cases l <;>
      first
      | exact absurd rfl hjl
      | exact dj hαβ
      | exact (dj hαβ).symm
      | exact dj hαγ
      | exact (dj hαγ).symm
      | exact dj hβγ
      | exact (dj hβγ).symm
  · intro j l hjl
    fin_cases j <;> fin_cases l <;>
      first
      | exact absurd rfl hjl
      | exact dj hαβ'
      | exact (dj hαβ').symm
      | exact dj hαγ'
      | exact (dj hαγ').symm
      | exact dj hβγ'
      | exact (dj hβγ').symm
  · intro j; fin_cases j <;> norm_num [abs_le]
  · intro j l hjl
    fin_cases j <;> fin_cases l <;> first | exact absurd rfl hjl | (simp; norm_num)

end TangleB
