/-
The star-shaped localisation graphs of the stable maps to the projective line.
-/
import Canon.Lemmas.StatementNotions.GromovWitten.ConifoldGraph
import Mathlib.Algebra.Order.Antidiag.Finsupp

/-!
# Stars of covers of the projective line

A localisation graph of the line is a star if all its edges meet in one vertex over the second fixed
point.  It stands for lines that cover the projective line and are joined in one point.

## Main definitions

* `StatementNotions.GromovWitten.starGraph`: a star, in its numberings.

## Main results

* `StatementNotions.GromovWitten.exists_starGraph_eq`: which graphs are stars.
* `StatementNotions.GromovWitten.finsum_starGraph`: a sum over the graphs of genus zero that sees only
  the stars.
-/

noncomputable section

open Finset GromovWitten

namespace StatementNotions.GromovWitten

variable {n : ℕ} (k : Fin (n + 1) → ℕ) (σ : Equiv.Perm (Fin (n + 2))) (o : Fin (n + 1) → Bool)

/-- The graph of `n + 1` covers of degrees `k e + 1` that meet over the second fixed point.  The
vertex `σ 0` lies there, the vertices `σ e.succ` over the first point, and the edge `e` ends at the
second point with `o e`. -/
abbrev starGraph : resolvedConifold.LocalizationGraph where
  numVertices := n + 2
  numEdges := n + 1
  place v := (if σ.symm v = 0 then 1 else 0 : Fin 2)
  genus _ := 0
  endVertex e b := σ (if b = o e then 0 else e.succ)
  endAxis _ _ := 1
  degree e := k e + 1
  degree_pos e := (k e).succ_pos
  adjacent e := by
    have key : resolvedConifold.Adjacent ((0 : Fin 2), 1) ((1 : Fin 2), 1) ∧
        resolvedConifold.Adjacent ((1 : Fin 2), 1) ((0 : Fin 2), 1) := by
      unfold ToricTriangulation.Adjacent
      decide
    cases h : o e
    · simpa [h] using key.2
    · simpa [h] using key.1
  connected v w := by
    have h (x : Fin (n + 2)) : Relation.EqvGen (fun a b => ∃ e : Fin (n + 1),
        σ (if false = o e then 0 else e.succ) = a ∧ σ (if true = o e then 0 else e.succ) = b)
        (σ 0) (σ x) := by
      refine Fin.cases (.refl _) (fun e => ?_) x
      cases h : o e
      · exact .rel _ _ ⟨e, by simp [h]⟩
      · exact .symm _ _ (.rel _ _ ⟨e, by simp [h]⟩)
    simpa using (h (σ.symm v)).symm.trans _ _ _ (h (σ.symm w))
  exists_edge v := by
    obtain ⟨x, rfl⟩ := σ.surjective v
    refine Fin.cases ⟨0, o 0, by simp⟩ (fun e => ⟨e, !o e, by simp⟩) x
  numEdges_pos := n.succ_pos

theorem totalGenus_starGraph : (starGraph k σ o).totalGenus = 0 := by
  simp [ToricTriangulation.LocalizationGraph.totalGenus]

theorem curveClass_starGraph :
    (starGraph k σ o).curveClass = conifoldClass (∑ e, (k e + 1)) := by
  simp only [ToricTriangulation.LocalizationGraph.curveClass, GopakumarVafa.curveClass_conifold,
    conifoldClass, sum_smul]

variable {k σ o} in
/-- The numberings of a star are different graphs. -/
theorem starGraph_injective {k' : Fin (n + 1) → ℕ} {σ' : Equiv.Perm (Fin (n + 2))}
    {o' : Fin (n + 1) → Bool} (H : starGraph k σ o = starGraph k' σ' o') :
    k = k' ∧ σ = σ' ∧ o = o' := by
  obtain ⟨-, -, hpl, -, hev, -, hde⟩ := ToricTriangulation.LocalizationGraph.mk.inj H
  have hpl' (v : Fin (n + 2)) : (if σ.symm v = 0 then 1 else 0 : Fin 2) =
    if σ'.symm v = 0 then 1 else 0 := congrFun (eq_of_heq hpl) v
  have hev' (e : Fin (n + 1)) (b : Bool) : σ (if b = o e then 0 else e.succ) =
    σ' (if b = o' e then 0 else e.succ) := congrFun (congrFun (eq_of_heq hev) e) b
  have hde' (e : Fin (n + 1)) : k e + 1 = k' e + 1 := congrFun (eq_of_heq hde) e
  have ho : o = o' := funext fun e => by
    by_contra hne
    have h1 := hpl' (σ 0)
    have h2 := hev' e (o e)
    rw [if_pos rfl, if_neg hne] at h2
    rw [σ.symm_apply_apply, if_pos rfl, h2, σ'.symm_apply_apply, if_neg (Fin.succ_ne_zero e)] at h1
    exact one_ne_zero h1
  subst ho
  refine ⟨funext fun e => Nat.succ_injective (hde' e), Equiv.ext fun x => ?_, rfl⟩
  refine Fin.cases ?_ (fun e => ?_) x
  · simpa using hev' 0 (o 0)
  · simpa using hev' e (!o e)

/-- **The graphs of genus zero whose vertices over the first fixed point lie on one edge each** are
the stars. -/
theorem exists_starGraph_eq {Γ : resolvedConifold.LocalizationGraph} (hg : ∀ v, Γ.genus v = 0)
    (hΓ : ∀ v, (Γ.place v : ℕ) = 0 → (Γ.flags v).length ≤ 1) :
    ∃ (n : ℕ) (k : Fin (n + 1) → ℕ) (σ : Equiv.Perm (Fin (n + 2))) (o : Fin (n + 1) → Bool),
      starGraph k σ o = Γ := by
  have hinj : ∀ e b e' b', Γ.endVertex e b = Γ.endVertex e' b' →
      (Γ.place (Γ.endVertex e b) : ℕ) = 0 → e = e' := fun e b e' b' h h0 => by
    have hm : ∀ e b, (e, b) ∈ Γ.flags (Γ.endVertex e b) := fun e b => by
      cases b <;> simp [ToricTriangulation.LocalizationGraph.flags]
    have key : ∀ (l : List (Fin Γ.numEdges × Bool)) (x y),
        l.length ≤ 1 → x ∈ l → y ∈ l → x = y := by
      rintro (_ | ⟨a, _ | ⟨b, l⟩⟩) x y h hx hy <;> simp_all
    exact congrArg Prod.fst (key _ _ _ (hΓ _ h0) (hm e b) (h ▸ hm e' b'))
  clear hΓ
  obtain ⟨V, E, pl, ge, ev, ea, de, hd, hadj, hcon, hex, hpos⟩ := Γ
  dsimp only at hg hinj
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
  have hp : ∀ p q : Fin 2 × Fin 3, resolvedConifold.Adjacent p q →
      p.2 = 1 ∧ q.2 = 1 ∧ q.1 = p.1 + 1 := by
    unfold ToricTriangulation.Adjacent
    decide
  have ho (f : Fin (m + 1)) : ∃ b, pl (ev f b) = (1 : Fin 2) ∧ pl (ev f !b) = (0 : Fin 2) := by
    have h := (hp _ _ (hadj f)).2.2
    have key : ∀ x y : Fin 2, y = x + 1 → x = 1 ∧ y = 0 ∨ y = 1 ∧ x = 0 := by decide
    rcases key _ _ h with h | h
    exacts [⟨false, h⟩, ⟨true, h⟩]
  choose o h1 h0 using ho
  have hex' := hex
  choose e b hv using hex'
  let r (v : Fin V) : Fin V := if (pl v : ℕ) = 1 then v else ev (e v) (o (e v))
  have hr1 (f) : r (ev f (o f)) = ev f (o f) := if_pos (by rw [h1]; rfl)
  have hr0 (f) : r (ev f !o f) = ev f (o f) := by
    have h := hinj _ _ _ _ (hv (ev f !o f)) (by rw [hv, h0]; rfl)
    have h' : (pl (ev f !o f) : ℕ) ≠ 1 := by
      rw [h0]
      exact zero_ne_one
    simp only [r, if_neg h', h]
  have hr (v w) : r v = r w := by
    induction hcon v w with
    | rel a b h =>
      obtain ⟨f, rfl, rfl⟩ := h
      have := (hr1 f).trans (hr0 f).symm
      cases h : o f <;> simp_all
    | refl a => rfl
    | symm a b _ ih => exact ih.symm
    | trans a b c _ _ ih ih' => exact ih.trans ih'
  have hc (f) : ev f (o f) = ev 0 (o 0) := (hr1 f).symm.trans ((hr _ _).trans (hr1 0))
  let s : Fin (m + 2) → Fin V := Fin.cons (ev 0 (o 0)) fun f => ev f !o f
  have hs : Function.Bijective s := by
    refine ⟨Fin.cons_injective_iff.2 ⟨?_, fun f f' h => hinj _ _ _ _ h (by rw [h0]; rfl)⟩,
      fun v => ?_⟩
    · rintro ⟨f, h⟩
      have := h0 f
      simp only at h
      rw [h, h1] at this
      exact absurd (congrArg Fin.val this : (1 : ℕ) = 0) one_ne_zero
    · by_cases h : (pl v : ℕ) = 1
      · exact ⟨0, ((if_pos h).symm.trans ((hr v _).trans (hr1 0))).symm⟩
      · refine ⟨(e v).succ, ?_⟩
        have hb : b v = !o (e v) := by
          refine Bool.eq_not_of_ne fun hb => h ?_
          rw [← hv v, hb, h1]
          rfl
        exact (congrArg (ev (e v)) hb.symm).trans (hv v)
  obtain rfl : m + 2 = V := by simpa using Fintype.card_of_bijective hs
  refine ⟨m, fun f => de f - 1, Equiv.ofBijective s hs, o, ?_⟩
  unfold starGraph
  congr 1
  · refine funext fun v => ?_
    obtain ⟨x, rfl⟩ := hs.2 v
    rw [Equiv.ofBijective_symm_apply_apply]
    refine Fin.cases ?_ (fun f => ?_) x
    · exact (h1 0).symm
    · exact (h0 f).symm
  · exact funext fun v => (hg v).symm
  · refine funext fun f => funext fun c => ?_
    by_cases h : c = o f
    · rw [if_pos h, h, hc]
      rfl
    · rw [if_neg h, Bool.eq_not_of_ne h]
      rfl
  · refine funext fun f => funext fun c => ?_
    cases c
    exacts [(hp _ _ (hadj f)).1.symm, (hp _ _ (hadj f)).2.1.symm]
  · exact funext fun f => Nat.sub_add_cancel (hd f)

/-- **A sum over the graphs of genus zero and degree `d` that sees only the stars.** -/
theorem finsum_starGraph {M : Type*} [AddCommMonoid M] {d : ℕ}
    (F : resolvedConifold.LocalizationGraph → M)
    (hF : ∀ Γ v, Γ.totalGenus = 0 → (Γ.place v : ℕ) = 0 → 1 < (Γ.flags v).length → F Γ = 0) :
    ∑ᶠ Γ : {Γ : resolvedConifold.LocalizationGraph //
        Γ.totalGenus = 0 ∧ Γ.curveClass = conifoldClass d}, F Γ =
      ∑ n ∈ range d, ∑ k ∈ finsuppAntidiag (univ : Finset (Fin (n + 1))) (d - (n + 1)),
        ∑ x : Equiv.Perm (Fin (n + 2)) × (Fin (n + 1) → Bool), F (starGraph k x.1 x.2) := by
  have hsum {n : ℕ} (k : Fin (n + 1) → ℕ) : ∑ e, (k e + 1) = ∑ e, k e + (n + 1) := by
    simp [sum_add_distrib]
  let f (x : Σ n : Fin d, finsuppAntidiag (univ : Finset (Fin (n + 1))) (d - (n + 1)) ×
      Equiv.Perm (Fin (n + 2)) × (Fin (n + 1) → Bool)) :
      {Γ : resolvedConifold.LocalizationGraph //
        Γ.totalGenus = 0 ∧ Γ.curveClass = conifoldClass d} :=
    ⟨starGraph x.2.1.1 x.2.2.1 x.2.2.2, totalGenus_starGraph .., by
      have h : ∑ e, x.2.1.1 e = d - (x.1 + 1) := (mem_finsuppAntidiag.1 x.2.1.2).1
      rw [curveClass_starGraph, hsum, h, Nat.sub_add_cancel x.1.2]⟩
  have hf : Function.Injective f := by
    rintro ⟨⟨n, hn⟩, ⟨k, hk⟩, σ, o⟩ ⟨⟨n', hn'⟩, ⟨k', hk'⟩, σ', o'⟩ H
    have h : n + 2 = n' + 2 := congrArg (fun Γ => Γ.1.numVertices) H
    obtain rfl : n = n' := by omega
    obtain ⟨h1, rfl, rfl⟩ := starGraph_injective (congrArg Subtype.val H)
    obtain rfl := DFunLike.coe_injective h1
    rfl
  have hs : Function.support (fun Γ : {Γ : resolvedConifold.LocalizationGraph //
      Γ.totalGenus = 0 ∧ Γ.curveClass = conifoldClass d} => F Γ) ⊆ Set.range f := by
    rintro ⟨Γ, hg, hc⟩ hΓ
    have h1 := numVertices_le_numEdges_add_one Γ
    have h2 : (∑ v, Γ.genus v) + Γ.numEdges + 1 - Γ.numVertices = 0 := hg
    obtain ⟨n, k, σ, o, rfl⟩ := exists_starGraph_eq
      (fun v => sum_eq_zero_iff.1 (show ∑ v, Γ.genus v = 0 by omega) v (mem_univ v))
      fun v hv => not_lt.1 fun h => hΓ (hF Γ v hg hv h)
    have h := GopakumarVafa.conifoldClass_injective ((curveClass_starGraph k σ o).symm.trans hc)
    rw [hsum] at h
    refine ⟨⟨⟨n, by omega⟩, ⟨Finsupp.equivFunOnFinite.symm k,
      mem_finsuppAntidiag.2 ⟨?_, subset_univ _⟩⟩, σ, o⟩, rfl⟩
    exact (Nat.eq_sub_of_add_eq h :)
  rw [← finsum_mem_univ, ← finsum_mem_inter_support, Set.univ_inter,
    ← Set.inter_eq_right.2 hs, finsum_mem_inter_support, finsum_mem_range hf,
    finsum_eq_sum_of_fintype, Fintype.sum_sigma, sum_range]
  refine sum_congr rfl fun n _ => ?_
  rw [Fintype.sum_prod_type]
  exact sum_coe_sort (finsuppAntidiag (univ : Finset (Fin (n + 1))) (d - (n + 1)))
    fun k => ∑ x : Equiv.Perm (Fin (n + 2)) × (Fin (n + 1) → Bool), F (starGraph k x.1 x.2)

end StatementNotions.GromovWitten
