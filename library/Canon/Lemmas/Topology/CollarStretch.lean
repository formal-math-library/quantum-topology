import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Analysis.Normed.Order.Lattice

/-!
# Stretching a collar over an added piece

A compact space with an open collar of its boundary absorbs a piece glued along a part `S` of the
boundary, when that piece is the product of `S` with intervals that shrink to points on the rim
of `S`: stretching the collar gives an embedding of the space onto the union.

## Main results

* `Topology.exists_collarStretch`
-/

open Set Topology

namespace Topology

variable {E N T : Type*} [TopologicalSpace E] [CompactSpace E] [T2Space E] [TopologicalSpace N]
  [TopologicalSpace T] [CompactSpace T]

/-- Let `c` be an open collar in the compact space `E`, let `f` embed `E` in `N` and let `G` put a
piece `{(p, u) | p ∈ S, -g p ≤ u ≤ 0}` outside the image of `f`, agreeing with `f` at height `0`,
where `g ≥ 0` vanishes off the closed set `S`. Then `E` maps injectively onto the union, each
boundary point `p ∈ S` going to the outer end of its interval. -/
theorem exists_collarStretch {c : C(T × Ici (0 : ℝ), E)} (hc : IsOpenEmbedding c)
    (f : C(E, N)) (hf : Function.Injective f) {S : Set T} (hS : IsClosed S) (g : C(T, ℝ))
    (hg : ∀ p, 0 ≤ g p) (hgS : ∀ p, p ∉ S → g p = 0) (G : C(T × ℝ, N))
    (hG0 : ∀ p ∈ S, G (p, 0) = f (c (p, ⟨0, self_mem_Ici⟩)))
    (hGinj : InjOn G {q | q.1 ∈ S ∧ -g q.1 ≤ q.2 ∧ q.2 < 0})
    (hGdisj : ∀ q : T × ℝ, q.1 ∈ S → -g q.1 ≤ q.2 → q.2 < 0 → G q ∉ range f) :
    ∃ F : C(E, N), Function.Injective F ∧
      range F = range f ∪ G '' {q | q.1 ∈ S ∧ q.2 ∈ Icc (-g q.1) 0} ∧
      (∀ p ∈ S, F (c (p, ⟨0, self_mem_Ici⟩)) = G (p, -g p)) ∧
      ∀ p ∉ S, F (c (p, ⟨0, self_mem_Ici⟩)) = f (c (p, ⟨0, self_mem_Ici⟩)) := by
  classical
  let toIci : Icc (0 : ℝ) 1 → Ici (0 : ℝ) := fun t => ⟨t, t.2.1⟩
  let u : T × Icc (0 : ℝ) 1 → ℝ := fun a => -g a.1 + (1 + g a.1) * a.2
  have hu : Continuous u := by fun_prop
  have hu1 : ∀ a, u a ≤ 1 := fun a => by
    have h := mul_le_of_le_one_right (show (0 : ℝ) ≤ 1 + g a.1 by linarith [hg a.1]) a.2.2.2
    show -g a.1 + (1 + g a.1) * (a.2 : ℝ) ≤ 1
    linarith
  have hug : ∀ a, -g a.1 ≤ u a := fun a => by
    have h := mul_nonneg (show (0 : ℝ) ≤ 1 + g a.1 by linarith [hg a.1]) a.2.2.1
    show -g a.1 ≤ -g a.1 + (1 + g a.1) * (a.2 : ℝ)
    linarith
  have huS : ∀ a, u a < 0 → a.1 ∈ S := fun a ha => by
    by_contra h
    have hg0 : g a.1 = 0 := hgS _ h
    have : u a = (a.2 : ℝ) := by show -g a.1 + _ = _; rw [hg0]; ring
    linarith [a.2.2.1]
  have huinj : ∀ a b : T × Icc (0 : ℝ) 1, a.1 = b.1 → u a = u b → a = b := fun a b h1 h2 => by
    have h3 : -g a.1 + (1 + g a.1) * (a.2 : ℝ) = -g a.1 + (1 + g a.1) * (b.2 : ℝ) :=
      h2.trans (by rw [h1])
    exact Prod.ext h1 (Subtype.ext
      (mul_left_cancel₀ (show (1 + g a.1) ≠ 0 by linarith [hg a.1]) (add_left_cancel h3)))
  let pos : T × Icc (0 : ℝ) 1 → T × Ici (0 : ℝ) := fun a =>
    (a.1, ⟨max (u a) 0, mem_Ici.2 (le_max_right _ _)⟩)
  let P : T × Icc (0 : ℝ) 1 → N :=
    fun a => if a.1 ∈ S ∧ u a ≤ 0 then G (a.1, u a) else f (c (pos a))
  have hPneg : ∀ a, a.1 ∈ S → u a ≤ 0 → P a = G (a.1, u a) := fun a h1 h2 => if_pos ⟨h1, h2⟩
  have hPpos : ∀ a, 0 ≤ u a → P a = f (c (pos a)) := fun a h => by
    by_cases h' : a.1 ∈ S ∧ u a ≤ 0
    · rw [hPneg a h'.1 h'.2, show u a = 0 from le_antisymm h'.2 h, hG0 _ h'.1]
      exact congrArg (f ∘ c) (Prod.ext rfl (Subtype.ext (by simp [pos, le_antisymm h'.2 h])))
    · exact if_neg h'
  have hP : Continuous P := by
    rw [← continuousOn_univ, show (univ : Set (T × Icc (0 : ℝ) 1)) =
      {a | a.1 ∈ S ∧ u a ≤ 0} ∪ {a | 0 ≤ u a} from (eq_univ_of_forall fun a => by
        rcases le_or_gt 0 (u a) with h | h
        · exact Or.inr h
        · exact Or.inl ⟨huS a h, h.le⟩).symm]
    refine ContinuousOn.union_of_isClosed ?_ ?_
      ((hS.preimage continuous_fst).inter (isClosed_le hu continuous_const))
      (isClosed_le continuous_const hu)
    · exact (G.continuous.comp (continuous_fst.prodMk hu)).continuousOn.congr
        fun a ha => hPneg a ha.1 ha.2
    · exact ((f.continuous.comp c.continuous).comp (continuous_fst.prodMk
        ((hu.max continuous_const).subtype_mk _))).continuousOn.congr fun a ha => hPpos a ha
  let K : Set E := (c '' {a | (a.2 : ℝ) < 1})ᶜ
  have hK : IsClosed K :=
    (hc.isOpenMap _ (isOpen_lt (by fun_prop) continuous_const)).isClosed_compl
  have := isCompact_iff_compactSpace.1 hK.isCompact
  have hKc : ∀ a : T × Ici (0 : ℝ), c a ∈ K → 1 ≤ (a.2 : ℝ) := fun a ha =>
    not_lt.1 fun h => ha ⟨a, h, rfl⟩
  let q : C((T × Icc (0 : ℝ) 1) ⊕ K, E) :=
    ⟨Sum.elim (fun a => c (a.1, toIci a.2)) Subtype.val, by fun_prop⟩
  have hq : IsQuotientMap q := q.continuous.isClosedMap.isQuotientMap q.continuous fun x => by
    by_cases hx : x ∈ K
    · exact ⟨.inr ⟨x, hx⟩, rfl⟩
    · obtain ⟨a, ha, rfl⟩ := not_not.1 hx
      exact ⟨.inl (a.1, ⟨a.2, a.2.2, ha.out.le⟩), rfl⟩
  let F₀ : C((T × Icc (0 : ℝ) 1) ⊕ K, N) :=
    ⟨Sum.elim P fun x => f x, continuous_sum_dom.2 ⟨hP, f.continuous.comp continuous_subtype_val⟩⟩
  -- the seam between the collar and the rest
  have hseam : ∀ (a : T × Icc (0 : ℝ) 1) (x : K), c (a.1, toIci a.2) = x → P a = f x :=
    fun a x h => by
      have ha : (a.2 : ℝ) = 1 := le_antisymm a.2.2.2 (hKc (a.1, toIci a.2) (h ▸ x.2))
      have hua : u a = 1 := by show -g a.1 + (1 + g a.1) * (a.2 : ℝ) = 1; rw [ha]; ring
      rw [hPpos a (by linarith), ← h]
      exact congrArg (f ∘ c) (Prod.ext rfl (Subtype.ext (by simp [pos, toIci, hua, ha])))
  have hfac : Function.FactorsThrough F₀ q := by
    rintro (a | x) (b | y) h
    · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (hc.injective h)
      exact congrArg P (Prod.ext h1 (Subtype.ext (congrArg Subtype.val h2 :)))
    · exact hseam a y h
    · exact (hseam b x h.symm).symm
    · exact congrArg f h
  let F := hq.lift F₀ hfac
  have hFq : ∀ s, F (q s) = F₀ s := fun s => DFunLike.congr_fun (hq.lift_comp F₀ hfac) s
  -- the two pieces of the collar
  have hcases : ∀ a, (u a < 0 ∧ P a = G (a.1, u a)) ∨ (0 ≤ u a ∧ P a = f (c (pos a))) :=
    fun a => by
      rcases le_or_gt 0 (u a) with h | h
      · exact Or.inr ⟨h, hPpos a h⟩
      · exact Or.inl ⟨h, hPneg a (huS a h) h.le⟩
  have hPK : ∀ (a : T × Icc (0 : ℝ) 1) (x : K), P a = f x → c (a.1, toIci a.2) = x := by
    intro a x h
    rcases hcases a with ⟨hn, he⟩ | ⟨hp, he⟩
    · exact absurd ⟨x.1, (h.symm.trans he)⟩ (hGdisj (a.1, u a) (huS a hn) (hug a) hn)
    · have hx : c (pos a) = x := hf (he.symm.trans h)
      have h1 : (1 : ℝ) ≤ max (u a) 0 := hKc (pos a) (hx ▸ x.2)
      have hua : u a = 1 := le_antisymm (hu1 a) (by rwa [max_eq_left hp] at h1)
      have ha : (a.2 : ℝ) = 1 := by
        have h2 : -g a.1 + (1 + g a.1) * (a.2 : ℝ) = 1 := hua
        exact mul_left_cancel₀ (show (1 + g a.1) ≠ 0 by linarith [hg a.1]) (by linarith)
      rw [← hx]
      exact congrArg c (Prod.ext rfl (Subtype.ext (by simp [pos, toIci, hua, ha])))
  refine ⟨F, fun x y hxy => ?_, ?_, fun p hp => ?_, fun p hp => ?_⟩
  · obtain ⟨s, rfl⟩ := hq.surjective x
    obtain ⟨s', rfl⟩ := hq.surjective y
    rw [hFq, hFq] at hxy
    rcases s with a | x <;> rcases s' with b | y
    · change P a = P b at hxy
      show c (a.1, toIci a.2) = c (b.1, toIci b.2)
      rcases hcases a with ⟨ha, ea⟩ | ⟨ha, ea⟩ <;> rcases hcases b with ⟨hb, eb⟩ | ⟨hb, eb⟩ <;>
        rw [ea, eb] at hxy
      · obtain ⟨h1, h2⟩ := Prod.ext_iff.1
          (hGinj ⟨huS a ha, hug a, ha⟩ ⟨huS b hb, hug b, hb⟩ hxy)
        rw [huinj a b h1 h2]
      · exact absurd ⟨_, hxy.symm⟩ (hGdisj (a.1, u a) (huS a ha) (hug a) ha)
      · exact absurd ⟨_, hxy⟩ (hGdisj (b.1, u b) (huS b hb) (hug b) hb)
      · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (hc.injective (hf hxy))
        have h2' : max (u a) 0 = max (u b) 0 := congrArg Subtype.val h2
        rw [max_eq_left ha, max_eq_left hb] at h2'
        rw [huinj a b h1 h2']
    · exact hPK a y hxy
    · exact (hPK b x hxy.symm).symm
    · exact hf hxy
  · refine Subset.antisymm ?_ ?_
    · rintro _ ⟨x, rfl⟩
      obtain ⟨s, rfl⟩ := hq.surjective x
      rw [hFq]
      rcases s with a | x
      · rcases hcases a with ⟨ha, ea⟩ | ⟨-, ea⟩
        · exact Or.inr ⟨(a.1, u a), ⟨huS a ha, hug a, ha.le⟩, ea.symm⟩
        · exact Or.inl ⟨_, ea.symm⟩
      · exact Or.inl ⟨_, rfl⟩
    · have hsolve : ∀ (p : T) (v : ℝ), -g p ≤ v → v ≤ 1 →
          ∃ a : T × Icc (0 : ℝ) 1, a.1 = p ∧ u a = v := fun p v h1 h2 => by
        have h0 : (0 : ℝ) < 1 + g p := by linarith [hg p]
        refine ⟨(p, ⟨(v + g p) / (1 + g p), div_nonneg (by linarith) h0.le,
          (div_le_one h0).2 (by linarith)⟩), rfl, ?_⟩
        show -g p + (1 + g p) * ((v + g p) / (1 + g p)) = v
        field_simp
        ring
      rintro z (⟨x, rfl⟩ | ⟨⟨p, v⟩, ⟨hp, hv1, hv2⟩, rfl⟩)
      · by_cases hx : x ∈ K
        · exact ⟨q (.inr ⟨x, hx⟩), hFq _⟩
        · obtain ⟨b, hb, rfl⟩ := not_not.1 hx
          obtain ⟨a, h1, h2⟩ := hsolve b.1 b.2 (by linarith [hg b.1, b.2.2.out]) hb.out.le
          refine ⟨q (.inl a), (hFq _).trans ((hPpos a (h2 ▸ b.2.2.out)).trans ?_)⟩
          exact congrArg (f ∘ c) (Prod.ext h1 (Subtype.ext (by simp [pos, h2, b.2.2.out])))
      · obtain ⟨a, h1, h2⟩ := hsolve p v hv1 (by linarith [hv2])
        refine ⟨q (.inl a), (hFq _).trans ((hPneg a (h1 ▸ hp) (h2 ▸ hv2)).trans ?_)⟩
        rw [h1, h2]
  · refine (hFq (.inl (p, ⟨0, le_rfl, zero_le_one⟩))).trans ?_
    have h0 : u (p, ⟨0, le_rfl, zero_le_one⟩) = -g p := by simp [u]
    show P _ = _
    rw [hPneg _ hp (by rw [h0]; linarith [hg p]), h0]
  · refine (hFq (.inl (p, ⟨0, le_rfl, zero_le_one⟩))).trans ?_
    have h0 : u (p, ⟨0, le_rfl, zero_le_one⟩) = 0 := by simp [u, hgS p hp]
    show P _ = _
    rw [hPpos _ h0.ge]
    exact congrArg (f ∘ c) (Prod.ext rfl (Subtype.ext (by simp [pos, h0])))

end Topology
