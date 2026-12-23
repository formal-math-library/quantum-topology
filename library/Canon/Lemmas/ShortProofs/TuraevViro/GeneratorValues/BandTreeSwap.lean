/-
Tree values of bands with the circles erased first.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.BandTreePaths
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.ErasureChainSwap
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.SpineValue

/-!
# The order of the listed sides

The points on the circles of a band and those on its arcs have no edge between them that both
erasures change, so the points on the circles may be erased first, with the same tree value.

## Main results

* `IsBandTreeValue.swap`: **the circles first.**
-/

universe w v u t

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory hiding SimpleClass
open MonoidalCategory Autonomous TensorCat StringNet
open TuraevViro.Excision (leftDualColours)

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [PivotalCategoryB C] [IsFusion k C] {Rm κ : Type t} [Finite Rm] [Fintype κ]
  {r : {r : SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out}} {w : k}
  {S : BandShape C Rm κ} {pair : Rm → Rm} {b₀ : Rm} {sgn : Rm → Bool} {a c b : List Rm}
  {T : TreeShape} {σ τ : Rm → Rm} {d : Rm → κ}
  {Φ : (∀ lam q, 𝟙_ C ⟶ S.rootObj lam q) →
    (∀ lam i, (𝟙_ C ⟶ S.discObj lam i) →ₗ[k] k) → k}
  {B : Center C} {f : 𝟙_ C ⟶ B.1}

open Classical in
/-- **The circles first.**  In the list `a ++ c ++ b` the sides `c` are followed by sides along
discs and the sides `a` are not; the tree value is that for `c ++ a ++ b`. -/
theorem IsBandTreeValue.swap (hf : IsBandTreeValue k r w S pair b₀ sgn (a ++ c ++ b) T Φ B f)
    (hS : IsTreePathShape { S with sign := sgn } pair (a ++ c ++ b) b₀ T σ τ d)
    (hc : ∀ x ∈ c, pair (S.next x) = S.next x) (hcp : ∀ x ∈ c, pair x = x)
    (ha : ∀ x ∈ a, pair (S.next x) ≠ S.next x ∧ pair x ≠ x) (hb : b ≠ []) :
    IsBandTreeValue k r w S pair b₀ sgn (c ++ a ++ b) T Φ B f := by
  obtain ⟨D, V, E, F, i, M, o, base, Y, Γ, j, disc, h, p, hp, x, hx, D', V', E', F', i', M', o',
    base', Z', ι, L, f₀, hT, e, P, rfl⟩ := hf
  have h' := h.reorient hp
  have hinj := h.band.cutRim.injective
  have hsub : ∀ v ∈ c, v ∈ a ++ c ++ b := fun v hv => by simp [hv]
  have hmemc : ∀ v ∈ c, ∀ u ∈ a, u ≠ v ∧ u ≠ S.next v := fun v hv u hu =>
    ⟨fun e => (ha u hu).2 (e ▸ hcp v hv), fun e => (ha u hu).2 (e ▸ hc v hv)⟩
  have hbase := hS.base_ne h'
  have hrot : ∀ v ∈ c, M.rot (M.rot (j v)) = j v ∧ M.rot (j v) ≠ j v ∧
      p.1 (M.rot (j v)) = !p.1 (j v) := fun v hv => by
    rcases hS.valency v (hsub v hv) with ⟨h₁, -, -⟩ | ⟨-, i, u, w, hs⟩
    · exact absurd (hc v hv) h₁
    change S.side i = u ++ v :: S.next v :: w at hs
    have hit : ∀ m (hm : m < (S.side i).length), M.flip (j ((S.side i)[m])) =
        (⇑(M.rot⁻¹ * M.flip))^[m] (base.1 (disc i)) := fun m hm => by
      have e := List.getElem_of_eq (h.band.side_eq i) (i := m) (by simpa using hm)
      rw [List.getElem_map] at e
      exact e.trans (List.getElem_iterate ..)
    have e₁ := hit u.length (by simp [hs])
    have e₂ := hit (u.length + 1) (by simp [hs])
    simp only [hs, List.getElem_append_right, le_refl, Nat.sub_self,
      List.getElem_cons_zero] at e₁
    simp only [hs, List.getElem_append_right, Nat.le_add_right,
      Nat.add_sub_cancel_left, List.getElem_cons_succ, List.getElem_cons_zero] at e₂
    rw [h.rot_rim, e₂, Function.iterate_succ_apply', ← e₁, Equiv.Perm.mul_apply, M.flip_flip]
    refine ⟨M.rot.apply_symm_apply _, fun e => ?_, ?_⟩
    · have := h.ne_flip_side v (hc v hv)
      rw [Function.iterate_succ_apply', ← e₁, Equiv.Perm.mul_apply, M.flip_flip] at e₂
      exact this (e ▸ e₂.symm)
    · have e₃ : M.flip (j (S.next v)) = (M.rot⁻¹ : Equiv.Perm D) (j v) := by
        rw [e₂, Function.iterate_succ_apply', ← e₁, Equiv.Perm.mul_apply, M.flip_flip]
      rw [← e₃, hp, show sgn (S.next v) = sgn v from hS.sign_eq v (hsub v hv)]
      have := p.2 (j v)
      rw [hp] at this
      rw [this]
  have hnd : ((c.map j).map M.vert).Nodup := by
    have hn : (a ++ c ++ b).Nodup := hS.nodup.1
    rw [List.map_map]
    refine (List.nodup_map_iff_inj_on (List.nodup_append.1
      (List.nodup_append.1 hn).1).2.1).2 fun u hu v hv e => ?_
    obtain ⟨n, hn⟩ := ((M.vert_eq_iff _ _).1 e).exists_nat_pow_eq
    obtain ⟨hrr, -, -⟩ := hrot u hu
    have horb : ∀ m, (M.rot ^ m) (j u) = j u ∨ (M.rot ^ m) (j u) = M.rot (j u) := fun m => by
      induction m with
      | zero => exact Or.inl rfl
      | succ m ih =>
        rw [pow_succ', Equiv.Perm.mul_apply]
        rcases ih with e | e <;> rw [e]
        exacts [Or.inr rfl, Or.inl hrr]
    rcases horb n with e' | e' <;> rw [hn] at e'
    · exact (hinj e').symm
    · rw [h.rot_rim] at e'
      exact absurd e' (h.ne_flip_side v (hc u hu))
  obtain ⟨Db, Vb, Eb, Fb, _, Mb, ob, bb, Zb, κb, Tb, Pb⟩ := exists_vertexChain k M p base.1 base.2
    (leftDualColours Y) (c.map j)
    (fun v hv => by obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hv; exact hrot u hu) hnd
    (fun g v hv => by
      obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hv
      exact hbase g _ (List.mem_map_of_mem (hsub u hu)))
    (fun u₀ v₀ w₀ hl => by
      obtain ⟨u₁, r₁, hl₁, rfl, hr⟩ := List.map_eq_append_iff.1 hl
      obtain ⟨v₁, w₁, rfl, rfl, rfl⟩ := List.map_eq_cons_iff.1 hr
      have hv₁ : v₁ ∈ c := by rw [hl₁]; simp
      rcases hS.path (a ++ u₁) v₁ (w₁ ++ b) (by simp [hl₁]) with ⟨a', ha', e⟩ | ⟨h₁, h₂⟩
      · change S.next a' = v₁ at e
        rcases List.mem_append.1 ha' with hq | hq
        · exact absurd (e ▸ hcp v₁ hv₁) (ha a' hq).1
        · exact Or.inr ⟨_, List.mem_map_of_mem hq, by rw [h.rot_rim, e]⟩
      · refine Or.inl fun z hz => ?_
        obtain ⟨a', ha', rfl⟩ := List.mem_map.1 hz
        exact ⟨(h.ne_flip_side a' (hcp v₁ hv₁)).symm,
          fun e => h₁ a' (hsub a' ha') (hinj (M.flip.injective (e.trans (h.rot_rim a')))).symm⟩)
  obtain ⟨T', P', hT'⟩ := (show VertexChain k M p base.1 (leftDualColours Y) M' o' base' Z' ι
      (a.map j ++ c.map j ++ b.map j) L by rwa [← List.map_append, ← List.map_append]).exists_swap
    (fun e => hb (List.map_eq_nil_iff.1 e)) Pb fun v hv u hu z hz => by
      obtain ⟨v, hv', rfl⟩ := List.mem_map.1 hv
      obtain ⟨u, hu', rfl⟩ := List.mem_map.1 hu
      obtain ⟨hne, hne'⟩ := hmemc v hv' u hu'
      obtain ⟨hd, -⟩ := ha u hu'
      rw [h.rot_rim u]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl | rfl
      · refine ⟨fun e => hne (hinj e).symm, fun e => ?_⟩
        rw [h.flip_pair _ hd] at e
        exact hS.nodup.2 u (by simp [hu']) v (hsub v hv') hd (hinj e)
      · refine ⟨(h.ne_flip_side u (hcp v hv')).symm, fun e => ?_⟩
        rw [h.flip_pair _ hd] at e
        exact h.ne_flip_side _ (hcp v hv') e.symm
      · rw [h.rot_rim v, M.flip_flip]
        refine ⟨fun e => hne' (hinj e).symm, fun e => ?_⟩
        exact h.ne_flip_side (S.next u) (hc v hv') (by rw [e, M.flip_flip])
  refine ⟨D, V, E, F, i, M, o, base, Y, Γ, j, disc, h, p, hp, x, hx, D', V', E', F', i', M', o',
    base', Z', ι, T', f₀, hT, e, ?_, by rw [hT']⟩
  rwa [List.map_append, List.map_append]

end ShortProofs.TuraevViroExtended
