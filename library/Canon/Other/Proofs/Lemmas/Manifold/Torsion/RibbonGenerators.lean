import Canon.Other.Proofs.Lemmas.Manifold.Torsion.CollarPotential
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.CoreShift
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.DualCyclePotential
import Mathlib.Algebra.Group.Subgroup.Finsupp

/-!
# Ribbon cycles generate the cycles of a collar

About a full subcomplex of dimension at most one in a closed oriented three-manifold there are
finitely many ribbon cycles whose loops at any small distance generate the one-cycles of the
punctured collar up to boundaries.

## Main results

* `Canon.SmoothTriangulation.exists_isCoreComplex`;
* `Canon.SmoothTriangulation.IsFlagSubdivision.exists_ribbonCycles_starWeight`.
-/

noncomputable section

open Set Function
open scoped Manifold

namespace Canon.SmoothTriangulation

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) 1 M] {T T' : SmoothTriangulation 3 M}
  {F : Fin T'.numVertices → Finset (Fin T.numVertices)}

/-- The faces of a closed oriented three-manifold and a full subcomplex of dimension at most one
have signs that cancel at every triangle, and the tetrahedra round a middle face are joined
through middle triangles. -/
theorem exists_isCoreComplex (T : SmoothTriangulation 3 M) (hor : IsOrientableManifold 3 M)
    (hb : manifoldBoundary 3 M = ∅) {C : Finset (Fin T.numVertices)}
    (hC : ∀ s ∈ T.complex.faces, s ⊆ C → s.card ≤ 2) :
    ∃ o, IsCoreComplex T.complex.faces C o ∧
      ∀ x, IsMiddleFace T.complex.faces C x → ∀ t ∈ T.complex.faces, ∀ t' ∈ T.complex.faces,
        t.card = 4 → t'.card = 4 → x ⊆ t → x ⊆ t' →
        Relation.ReflTransGen (AdjacentAbove T.complex.faces C x) t t' := by
  classical
  let σ := {s : Finset (Fin T.numVertices) // s ∈ T.complex.faces}
  let _ : Fintype σ := Fintype.ofFinite σ
  have hne : ∀ s ∈ T.complex.faces, s.Nonempty := fun s hs =>
    (T.complex.isRelLowerSet_faces hs).1
  have hcard : ∀ s : σ, s.1.card = (s.1.card - 1) + 1 := fun s => by
    have := (hne _ s.2).card_pos
    omega
  have hrange : ∀ A, (∃ q : σ, q.1 = A) ↔ A ∈ T.complex.faces :=
    fun A => ⟨fun ⟨q, e⟩ => e ▸ q.2, fun hA => ⟨⟨A, hA⟩, rfl⟩⟩
  have hS := T.toTriangulation.isSphereLinked hor.1 hb (σ := σ) Subtype.val
    (fun s => s.1.card - 1) Subtype.val_injective hcard hrange
  obtain ⟨o, ho⟩ := T.toTriangulation.exists_isExactAbove hor hb (σ := σ) Subtype.val
    (fun s => s.1.card - 1) Subtype.val_injective hcard hrange
  let o' : Finset (Fin T.numVertices) → ℤ := fun s =>
    if hs : s ∈ T.complex.faces then o ⟨s, hs⟩ else 0
  have hle : ∀ s ∈ T.complex.faces, s.card ≤ 4 := fun s hs => by
    have h := hS.deg_le ⟨s, hs⟩
    have := (hne s hs).card_pos
    change s.card - 1 ≤ 3 at h
    omega
  have hdeg : ∀ s : σ, s.1.card - 1 = 3 ↔ s.1.card = 4 := fun s => by
    have := (hne _ s.2).card_pos
    omega
  refine ⟨o',
    { mem_of_subset := fun s hs A hA hA' => (T.complex.isRelLowerSet_faces hs).2 hA hA'
      nonempty := hne
      card_le := hle
      card_core_le := hC
      exists_tet := fun s hs => by
        obtain ⟨t, hst, ht⟩ := hS.exists_top ⟨s, hs⟩
        exact ⟨t.1, t.2, hst, (hdeg t).1 ht⟩
      isUnit_sign := fun t ht ht4 => by
        simp only [o', dif_pos ht]
        exact ho.isUnit_top ((hdeg ⟨t, ht⟩).2 ht4)
      exists_opposite := fun b hb hb3 => ?_ }, fun x hx t ht t' ht' ht4 ht4' hxt hxt' => ?_⟩
  · obtain ⟨u, u', huu, heq⟩ := Finset.card_eq_two.1
      (hS.card_top ⟨b, hb⟩ (show b.card - 1 = 2 by omega))
    have hmem : ∀ q : σ, b ⊆ q.1 ∧ q.1.card = 4 ↔ q = u ∨ q = u' := fun q => by
      have := congrArg (q ∈ ·) heq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, eq_iff_iff, hdeg] at this
      exact this
    refine ⟨u.1, u'.1, fun e => huu (Subtype.ext e), fun v => ⟨fun ⟨hv, hv4, hbv⟩ =>
      ((hmem ⟨v, hv⟩).1 ⟨hbv, hv4⟩).imp (congrArg Subtype.val) (congrArg Subtype.val), ?_⟩, ?_⟩
    · rintro (rfl | rfl)
      exacts [⟨u.2, ((hmem u).2 (.inl rfl)).2, ((hmem u).2 (.inl rfl)).1⟩,
        ⟨u'.2, ((hmem u').2 (.inr rfl)).2, ((hmem u').2 (.inr rfl)).1⟩]
    · refine Eq.trans ?_ (ho.incidence_cycle ⟨b, hb⟩)
      rw [← Finset.sum_subset (Finset.subset_univ {u, u'}) fun q _ hq => of_not_not fun h => ?_]
      · simp [Finset.sum_pair huu, o', u.2, u'.2]
      · refine hq (Finset.mem_insert.2 (((hmem q).1 ⟨?_, ?_⟩).imp_right Finset.mem_singleton.2))
        · exact (subset_of_simplexIncidence_ne_zero hcard (left_ne_zero_of_mul h)).1
        · exact (hdeg q).1 (ho.deg_of_top (right_ne_zero_of_mul h))
  · have hwalk := hS.adjAbove ⟨x, hx.mem⟩ ⟨t, ht⟩ ⟨t', ht'⟩ ((hdeg ⟨t, ht⟩).2 ht4)
      ((hdeg ⟨t', ht'⟩).2 ht4') hxt hxt'
    refine Relation.ReflTransGen.lift Subtype.val (fun q q' hq => ?_) _ _ hwalk
    obtain ⟨r, hr, hxr, hrq, hrq', hq3, hq3'⟩ := hq
    have hr3 : r.1.card = 3 := by
      have := (hne _ r.2).card_pos
      change r.1.card - 1 = 2 at hr
      omega
    exact ⟨q.2, (hdeg q).1 hq3, q'.2, (hdeg q').1 hq3', r.1, hx.of_subset r.2 hxr, hr3, hxr, hrq,
      hrq'⟩

variable [Nonempty M]

/-- A homomorphism on the one-chains of the manifold, read on the coordinates of a collar. -/
def collarHom (F : Fin T'.numVertices → Finset (Fin T.numVertices))
    (C : Finset (Fin T.numVertices)) (a b : ℝ) {A : Type} [AddCommGroup A]
    (Ψ : singularChains M 1 →+ A) : singularChains (Fin T'.numVertices → ℝ) 1 →+ A :=
  Ψ.comp ((pushChain ⟨fun y : ↥(collarCoords F C a b) => T'.homeo ⟨y.1, y.2.1⟩,
    T'.homeo.continuous.comp (continuous_subtype_val.subtype_mk _)⟩ 1).comp
      (chainRestriction (collarCoords F C a b) 1))

omit [Nonempty M] in
open Classical in
/-- Read on coordinates, a homomorphism that kills the boundaries of a collar kills those of the
coordinates of the collar. -/
theorem collarHom_boundary {C : Finset (Fin T.numVertices)} {a b : ℝ} {A : Type} [AddCommGroup A]
    {Ψ : singularChains M 1 →+ A}
    (hΨ : ∀ d ∈ chainsWithin
        (T'.offWeight (Finset.univ.filter fun v => ¬F v ⊆ C) ⁻¹' Ioo a b) 2,
      Ψ (singularBoundary M 1 d) = 0)
    {d : singularChains (Fin T'.numVertices → ℝ) 2}
    (hd : d ∈ chainsWithin (collarCoords F C a b) 2) :
    collarHom F C a b Ψ (singularBoundary _ 1 d) = 0 := by
  rw [← pushChain_chainRestriction hd, ← pushChain_singularBoundary]
  simp only [collarHom, AddMonoidHom.comp_apply]
  rw [chainRestriction_pushChain, pushChain_singularBoundary]
  refine hΨ _ (pushChain_mem _ (fun y => ?_) _)
  change T'.offWeight _ (T'.homeo ⟨y.1, y.2.1⟩) ∈ Ioo a b
  simpa [offWeight] using y.2.2

open Classical in
/-- Finitely many ribbon cycles, one on a side of each dual cycle, generate the one-cycles of a
punctured collar, and on their loops a homomorphism that kills the boundaries of the collar is
minus the sum of the weights of its stars round the dual cycles. -/
theorem IsFlagSubdivision.exists_ribbonCycles_starWeight (h : T.IsFlagSubdivision T' F)
    (hor : IsOrientableManifold 3 M) (hb : manifoldBoundary 3 M = ∅)
    {C : Finset (Fin T.numVertices)} (hC : ∀ s ∈ T.complex.faces, s ⊆ C → s.card ≤ 2)
    {δ : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) 1) :
    ∃ (ι : Type) (_ : Fintype ι) (R : ι → RibbonCycle F C δ) (k : ι → ℕ)
      (τ : ι → ℕ → Finset (Fin T.numVertices))
      (vtx : Finset (Fin T.numVertices) → Fin T'.numVertices),
      (∀ s ∈ T.complex.faces, F (vtx s) = s) ∧
      (∀ i, IsDualCycle T.complex.faces C (k i) (τ i) ∧
        (R i).side = Finset.univ.filter fun v => F v ∈ dualCycleSide (k i) (τ i)) ∧
      (∀ k₀ τ₀, IsDualCycle T.complex.faces C k₀ τ₀ → ∃ i, k i = k₀ ∧ τ i = τ₀) ∧
      (∀ a b : ℝ, 0 ≤ a → b ≤ 1 → ∀ lam (hlam : lam ∈ Icc (0 : ℝ) 1), lam ∈ Ioo a b →
        ∀ (A : Type) [AddCommGroup A] (Ψ : singularChains M 1 →+ A),
          (∀ d ∈ chainsWithin
              (T'.offWeight (Finset.univ.filter fun v => ¬F v ⊆ C) ⁻¹' Ioo a b) 2,
            Ψ (singularBoundary M 1 d) = 0) →
          ∀ i, Ψ (pathSimplex ⟨fun t => (R i).loop lam t,
              ((R i).continuous_loop hlam).comp continuous_subtype_val⟩).toChain =
            -∑ j ∈ Finset.range (k i),
              (starWeight F C vtx lam (collarHom F C a b Ψ) (vtx (τ i j ∩ τ i (j + 1)))
                  (vtx (τ i j)) -
                starWeight F C vtx lam (collarHom F C a b Ψ) (vtx (τ i j ∩ τ i (j + 1)))
                  (vtx (τ i (j + 1))))) ∧
      ∀ a b : ℝ, 0 ≤ a → b ≤ 1 → ∀ lam (hlam : lam ∈ Icc (0 : ℝ) 1), lam ∈ Ioo a b →
        ∀ c ∈ chainsWithin
            (T'.offWeight (Finset.univ.filter fun v => ¬F v ⊆ C) ⁻¹' Ioo a b) 1,
          singularBoundary M 0 c = 0 →
          ∃ n : ι → ℤ,
            ∃ d ∈ chainsWithin
                (T'.offWeight (Finset.univ.filter fun v => ¬F v ⊆ C) ⁻¹' Ioo a b) 2,
              singularBoundary M 1 d = c - ∑ i, n i • (pathSimplex
                ⟨fun t => (R i).loop lam t,
                  ((R i).continuous_loop hlam).comp continuous_subtype_val⟩).toChain := by
  classical
  obtain ⟨o, ho, hconn⟩ := T.exists_isCoreComplex hor hb hC
  have : Nonempty (Fin T'.numVertices) := by
    obtain ⟨s, -, hs⟩ := mem_iUnion₂.1 (T'.homeo.symm (Classical.arbitrary M)).2
    obtain ⟨v, -, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hs.1.2.trans_ne one_ne_zero)
    exact ⟨v⟩
  let vtx : Finset (Fin T.numVertices) → Fin T'.numVertices := invFun F
  have hvtx : ∀ s ∈ T.complex.faces, F (vtx s) = s := fun s hs => invFun_eq (h.exists_vertex hs)
  -- the dual cycles, each with a chain of corners and its ribbon
  let N := Fintype.card (Finset (Fin T.numVertices))
  let ext : ∀ {k : ℕ}, (Fin (k + 1) → Finset (Fin T.numVertices)) → ℕ →
      Finset (Fin T.numVertices) :=
    fun f i => f ⟨i % (_ + 1), Nat.mod_lt i (Nat.succ_pos _)⟩
  let ι := {c : Σ k : Fin N, (Fin (k + 1) → Finset (Fin T.numVertices)) //
    IsDualCycle T.complex.faces C (c.1 + 1) (ext c.2)}
  choose L hlen hnd hcorner hchain hsum using fun c : ι => ho.exists_ribbon_walk c.2
  let P : ι → ℕ → RibbonCorner (Fin T.numVertices) :=
    fun c i => (L c).getD (i % (L c).length) default
  have hper : ∀ c, P c (L c).length = P c 0 := fun c => by simp [P]
  have hPmem : ∀ c i, P c i ∈ L c := fun c i => by
    have hm : i % (L c).length < (L c).length := Nat.mod_lt i (by have := hlen c; omega)
    change (L c).getD (i % (L c).length) default ∈ L c
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm]
    exact List.getElem_mem hm
  have hclosed : ∀ c i, i ≤ (L c).length →
      (L c ++ [(L c).headD default]).getD i default = P c i := fun c i hi => by
    rcases hi.lt_or_eq with hlt | rfl
    · simp [P, List.getD_eq_getElem?_getD, List.getElem?_append_left hlt, Nat.mod_eq_of_lt hlt]
    · simp [P, List.getD_eq_getElem?_getD, List.headD_eq_head?_getD, List.head?_eq_getElem?]
  have hhead : ∀ c, (L c).headD default ∈ (L c).head? := fun c => by
    obtain ⟨p, l, e⟩ := List.exists_cons_of_ne_nil (show L c ≠ [] by
      intro e; have := hlen c; simp [e] at this)
    simp [e]
  have hstep : ∀ c, ∀ i < (L c).length, IsRibbonStep (P c i) (P c (i + 1)) := fun c i hi => by
    have h' := (hchain c _ (hhead c)).getElem i (by simp; omega)
    rw [← hclosed c i hi.le, ← hclosed c (i + 1) hi, List.getD_eq_getElem?_getD,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; omega),
      List.getElem?_eq_getElem (by simp; omega)]
    exact h'
  have hG : ∀ c : ι, ∀ g ∈ dualCycleSide (c.1.1 + 1) (ext c.1.2),
      IsMiddleFace T.complex.faces C g := fun c g hg => (c.2.middle_of_mem_side hg).1
  choose R hside hR using fun c : ι => h.exists_ribbonCycle (vtx := vtx) hδ hvtx (hG c)
    (fun g hg => (c.2.middle_of_mem_side hg).2.elim (fun e => .inr e.1) fun e => .inl e.1)
    (fun g hg x hx hgx => c.2.mem_side_of_subset ho hg hx hgx) (hlen c) (hper c)
    (fun i => hcorner c _ (hPmem c i))
    (fun i j e => by
      have hi : i % (L c).length < (L c).length := Nat.mod_lt i (by have := hlen c; omega)
      have hj : j % (L c).length < (L c).length := Nat.mod_lt j (by have := hlen c; omega)
      simp only [P, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
        List.getElem?_eq_getElem hj, Option.getD_some] at e
      exact (hnd c).getElem_inj_iff.1 e)
    (hstep c)
  have hall : ∀ k₀ τ₀, IsDualCycle T.complex.faces C k₀ τ₀ →
      ∃ i : ι, (i.1.1 : ℕ) + 1 = k₀ ∧ ext i.1.2 = τ₀ := fun k₀ τ₀ hτ => by
    have h3 := hτ.three_le
    have hkN : k₀ - 1 < N := by
      have := Finset.card_le_univ ((Finset.range k₀).image τ₀)
      rw [Finset.card_image_of_injOn (by simpa using hτ.injOn), Finset.card_range] at this
      omega
    have hk : k₀ - 1 + 1 = k₀ := by omega
    have hext : ext (k := k₀ - 1) (fun i => τ₀ i) = τ₀ := funext fun i => by
      change τ₀ (i % (k₀ - 1 + 1)) = τ₀ i
      rw [hk]; exact hτ.apply_mod i
    refine ⟨⟨⟨⟨k₀ - 1, hkN⟩, fun j => τ₀ j⟩, ?_⟩, hk, hext⟩
    change IsDualCycle _ C (k₀ - 1 + 1) (ext (k := k₀ - 1) fun j => τ₀ j)
    rw [hext, hk]
    exact hτ
  have hshift : ∀ (i : ι) (A : Type) [AddCommGroup A]
      (w : Finset (Fin T.numVertices) → Finset (Fin T.numVertices) → A),
      ∑ j ∈ Finset.range (i.1.1 + 1),
          (w (ext i.1.2 (j + 1) ∩ ext i.1.2 (j + 1 + 1)) (ext i.1.2 (j + 1)) -
            w (ext i.1.2 (j + 1) ∩ ext i.1.2 (j + 1 + 1)) (ext i.1.2 (j + 1 + 1))) =
        ∑ j ∈ Finset.range (i.1.1 + 1),
          (w (ext i.1.2 j ∩ ext i.1.2 (j + 1)) (ext i.1.2 j) -
            w (ext i.1.2 j ∩ ext i.1.2 (j + 1)) (ext i.1.2 (j + 1))) := fun i A _ w => by
    have hf := Finset.sum_range_succ (fun j =>
      w (ext i.1.2 j ∩ ext i.1.2 (j + 1)) (ext i.1.2 j) -
        w (ext i.1.2 j ∩ ext i.1.2 (j + 1)) (ext i.1.2 (j + 1))) (i.1.1 + 1)
    rw [Finset.sum_range_succ'] at hf
    have h0 : ext i.1.2 (i.1.1 + 1) = ext i.1.2 0 := by simpa using i.2.periodic 0
    have h1 : ext i.1.2 (i.1.1 + 1 + 1) = ext i.1.2 (0 + 1) := by
      rw [← i.2.periodic (0 + 1)]; ring_nf
    rw [h0, h1] at hf
    exact add_right_cancel hf
  have hvalues : ∀ a b : ℝ, 0 ≤ a → b ≤ 1 → ∀ lam (hlam : lam ∈ Icc (0 : ℝ) 1), lam ∈ Ioo a b →
      ∀ (A : Type) [AddCommGroup A] (Ψ : singularChains M 1 →+ A),
        (∀ d ∈ chainsWithin
            (T'.offWeight (Finset.univ.filter fun v => ¬F v ⊆ C) ⁻¹' Ioo a b) 2,
          Ψ (singularBoundary M 1 d) = 0) →
        ∀ i : ι, Ψ (pathSimplex ⟨fun t => (R i).loop lam t,
            ((R i).continuous_loop hlam).comp continuous_subtype_val⟩).toChain =
          -∑ j ∈ Finset.range (i.1.1 + 1),
            (starWeight F C vtx lam (collarHom F C a b Ψ) (vtx (ext i.1.2 j ∩ ext i.1.2 (j + 1)))
                (vtx (ext i.1.2 j)) -
              starWeight F C vtx lam (collarHom F C a b Ψ) (vtx (ext i.1.2 j ∩ ext i.1.2 (j + 1)))
                (vtx (ext i.1.2 (j + 1)))) := by
    intro a b ha hb' lam hlam hlam' A _ Ψ hΨ i
    set D := Finset.univ.filter fun v => ¬F v ⊆ C
    set Y := collarCoords F C a b
    set Φ := collarHom F C a b Ψ with hΦdef
    have hΦ : ∀ d ∈ chainsWithin Y 2, Φ (singularBoundary _ 1 d) = 0 :=
      fun d hd => collarHom_boundary hΨ hd
    let w : Finset (Fin T.numVertices) → Finset (Fin T.numVertices) → A :=
      fun x y => starWeight F C vtx lam Φ (vtx x) (vtx y)
    set m := (L i).length with hm
    have hm0 : 0 < m := by have := hlen i; omega
    have hmR : (0 : ℝ) < m := Nat.cast_pos.2 hm0
    have hcs := h.hom_cornerLoop hvtx hb' hlam' ha hΦ hδ (hG i) (hper i)
      (fun j => hcorner i _ (hPmem i j)) (hstep i)
    let γ : C(ℝ, Fin T'.numVertices → ℝ) := ⟨(R i).curve lam, (R i).continuous_curve lam⟩
    have haff : ∀ j < m, ∀ θ ∈ Icc (0 : ℝ) 1,
        γ ((1 - θ) * ((j : ℝ) / m) + θ * (((j + 1 : ℕ) : ℝ) / m)) =
        (1 - θ) • γ ((j : ℝ) / m) + θ • γ (((j + 1 : ℕ) : ℝ) / m) := fun j hj θ hθ => by
      have e₀ := hR i j hj 0 ⟨le_rfl, zero_le_one⟩ lam
      have e₁ := hR i j hj 1 ⟨zero_le_one, le_rfl⟩ lam
      simp only [sub_zero, one_mul, zero_mul, add_zero, one_smul, zero_smul, sub_self, zero_add]
        at e₀ e₁
      change (R i).curve lam _ = (1 - θ) • (R i).curve lam _ + θ • (R i).curve lam _
      rw [hR i j hj θ hθ lam, e₀, e₁]
    have hγY : ∀ t, γ t ∈ Y := fun t => by
      refine ⟨(R i).curve_mem hlam t, ?_⟩
      obtain ⟨s, -, -, ho'⟩ := (R i).exists_face t
      have e₁ : ∑ u ∈ D, (R i).coreWeight t u = 0 :=
        Finset.sum_eq_zero fun u hu => (R i).coreWeight_off t u (Finset.mem_filter.1 hu).2
      have e₂ : ∑ u ∈ D, (R i).outerWeight t u = 1 := by
        rw [← ho'.1.2]
        exact Finset.sum_subset (Finset.subset_univ _) fun u _ hu =>
          (R i).outerWeight_core t u (by simpa [D] using hu)
      change ∑ u ∈ D, γ t u ∈ Ioo a b
      simpa [γ, RibbonCycle.curve, Finset.sum_add_distrib, ← Finset.mul_sum, e₁, e₂] using hlam'
    have hpw := hom_piecewise_straight hΦ γ hγY (m := m) (u := fun j => (j : ℝ) / m) haff
    have hend : ∀ j < m, γ ((j : ℝ) / m) = (1 - lam) • (cornerWeights vtx δ (P i j)).1 +
          lam • (cornerWeights vtx δ (P i j)).2 ∧
        γ (((j + 1 : ℕ) : ℝ) / m) = (1 - lam) • (cornerWeights vtx δ (P i (j + 1))).1 +
          lam • (cornerWeights vtx δ (P i (j + 1))).2 := fun j hj =>
      ⟨by simpa [γ] using hR i j hj 0 ⟨le_rfl, zero_le_one⟩ lam,
        by simpa [γ] using hR i j hj 1 ⟨zero_le_one, le_rfl⟩ lam⟩
    rw [Finset.sum_congr rfl fun j hj => by
      rw [(hend j (Finset.mem_range.1 hj)).1, (hend j (Finset.mem_range.1 hj)).2], hcs] at hpw
    have hval : Φ (pushChain γ 1 (straightEdgeChain (((0 : ℕ) : ℝ) / m) ((m : ℝ) / m))) =
        Ψ (pathSimplex ⟨fun t => (R i).loop lam t,
          ((R i).continuous_loop hlam).comp continuous_subtype_val⟩).toChain := by
      rw [Nat.cast_zero, zero_div, div_self hmR.ne', straightEdgeChain, pushChain_toChain]
      simp only [Φ, collarHom, AddMonoidHom.comp_apply, chainRestriction, evalChain_toChain]
      rw [dif_pos (show range (γ.comp (straightSimplex ![(0 : ℝ), 1])) ⊆ collarCoords F C a b from
        range_subset_iff.2 fun t => hγY _), pushChain_toChain]
      refine congrArg Ψ (congrArg SingularSimplex.toChain (ContinuousMap.ext fun t => ?_))
      change T'.homeo ⟨(R i).curve lam _, _⟩ = (R i).loop lam (t 1)
      rw [RibbonCycle.loop, ← T'.toTriangulation.extend_apply]
      refine congrArg T'.extend (congrArg ((R i).curve lam) ?_)
      simp [straightSimplex_apply, Fin.sum_univ_two]
    rw [hval] at hpw
    rw [hpw, neg_inj]
    have hs := hsum i A w (fun x y u hx hy hu hxy hyu =>
      h.starWeight_add hvtx hb' hlam' ha hΦ (by rw [hvtx x hx.mem]; exact hx.not_subset)
        (by rw [hvtx x hx.mem]; exact hx.inter_nonempty)
        (by rw [hvtx x hx.mem, hvtx y hy]; exact hxy.subset)
        (by rw [hvtx y hy, hvtx u hu]; exact hyu.subset)) _ (hhead i)
    rw [stepSum_eq_sum_range _ _ default, List.length_append, List.length_singleton,
      Nat.add_sub_cancel] at hs
    refine Eq.trans (Eq.trans (Finset.sum_congr rfl fun j hj => ?_) hs) (hshift i _ w)
    have hj' := Finset.mem_range.1 hj
    rw [hclosed i j hj'.le, hclosed i (j + 1) hj']
  refine ⟨ι, Fintype.ofFinite ι, R, fun i => i.1.1 + 1, fun i => ext i.1.2,
    vtx, hvtx, fun i => ⟨i.2, hside i⟩, hall, hvalues, fun a b ha hb' lam hlam hlam' c hc hc0 => ?_⟩
  set D := Finset.univ.filter fun v => ¬F v ⊆ C
  set U := T'.offWeight D ⁻¹' Ioo a b
  set Y := collarCoords F C a b
  let z : ι → singularChains M 1 := fun i => (pathSimplex
    ⟨fun t => (R i).loop lam t,
      ((R i).continuous_loop hlam).comp continuous_subtype_val⟩).toChain
  let H : AddSubgroup (singularChains M 1) :=
    (chainsWithin U 2).map (singularBoundary M 1) ⊔ AddSubgroup.closure (range z)
  -- the quotient homomorphism read in coordinates
  let q := QuotientAddGroup.mk' H
  have hY : ∀ x : M, x ∈ U ↔ (T'.homeo.symm x).1 ∈ Y := fun x => by
    refine ⟨fun hx => ⟨(T'.homeo.symm x).2, ?_⟩, fun hx => ?_⟩
    · simpa [D, offWeight, U] using hx
    · simpa [D, offWeight, U] using hx.2
  let f : C(↥Y, M) := ⟨fun y => T'.homeo ⟨y.1, y.2.1⟩,
    T'.homeo.continuous.comp (continuous_subtype_val.subtype_mk _)⟩
  have hf : ∀ y : ↥Y, f y ∈ U := fun y => (hY _).2 (by simp [f, y.2])
  let g : C(↥U, ↥Y) := ⟨fun x => ⟨(T'.homeo.symm x.1).1, (hY _).1 x.2⟩,
    ((continuous_subtype_val.comp T'.homeo.symm.continuous).comp
      continuous_subtype_val).subtype_mk _⟩
  let Φ : singularChains (Fin T'.numVertices → ℝ) 1 →+ (singularChains M 1 : Type) ⧸ H :=
    collarHom F C a b q
  have hq : ∀ d ∈ chainsWithin U 2, q (singularBoundary M 1 d) = 0 := fun d hd =>
    (QuotientAddGroup.eq_zero_iff _).2 (AddSubgroup.mem_sup_left
      (AddSubgroup.mem_map_of_mem _ hd))
  have hΦ : ∀ d ∈ chainsWithin Y 2, Φ (singularBoundary _ 1 d) = 0 :=
    fun d hd => collarHom_boundary hq hd
  -- the loops give the sums round the dual cycles
  let w : Finset (Fin T.numVertices) → Finset (Fin T.numVertices) → _ :=
    fun x y => starWeight F C vtx lam Φ (vtx x) (vtx y)
  have hwadd : ∀ x y u, IsMiddleFace T.complex.faces C x → y ∈ T.complex.faces →
      u ∈ T.complex.faces → x ⊆ y → y ⊆ u → w x u = w x y + w y u := fun x y u hx hy hu hxy hyu =>
    h.starWeight_add hvtx hb' hlam' ha hΦ (by rw [hvtx x hx.mem]; exact hx.not_subset)
      (by rw [hvtx x hx.mem]; exact hx.inter_nonempty)
      (by rwa [hvtx x hx.mem, hvtx y hy]) (by rwa [hvtx y hy, hvtx u hu])
  have hloop : ∀ i : ι, ∑ j ∈ Finset.range (i.1.1 + 1),
      (w (ext i.1.2 j ∩ ext i.1.2 (j + 1)) (ext i.1.2 j) -
        w (ext i.1.2 j ∩ ext i.1.2 (j + 1)) (ext i.1.2 (j + 1))) = 0 := fun i => by
    have e := hvalues a b ha hb' lam hlam hlam' _ q hq i
    have hz : q (z i) = 0 := (QuotientAddGroup.eq_zero_iff _).2
      (AddSubgroup.mem_sup_right (AddSubgroup.subset_closure ⟨i, rfl⟩))
    exact neg_eq_zero.1 (e.symm.trans hz)
  obtain ⟨φ, hφ⟩ := ho.exists_potential_of_dualCycles hconn w hwadd fun k τ hτ => by
    obtain ⟨i, rfl, rfl⟩ := hall k τ hτ
    exact (hshift i _ w).trans (hloop i)
  -- a cycle of the collar has value zero
  set c' := pushChain g 1 (chainRestriction U 1 c)
  have hfg : pushChain f 1 c' = c := by
    rw [← pushChain_comp, show f.comp g = subtypeInclusion U from ContinuousMap.ext fun x =>
      T'.homeo.apply_symm_apply x.1, pushChain_chainRestriction hc]
  have hres0 : singularBoundary ↥U 0 (chainRestriction U 1 c) = 0 := by
    rw [← chainRestriction_pushChain U (singularBoundary _ 0 _), pushChain_singularBoundary,
      pushChain_chainRestriction hc, hc0, map_zero]
  have hzero : Φ (pushChain (subtypeInclusion Y) 1 c') = 0 := by
    refine h.hom_eq_zero_of_starWeight hvtx hb' hlam' ha hΦ (fun v => φ (F v))
      (fun v u hv hne hvu => ?_) (pushChain_mem _ (fun y => y.2) _) ?_
    · have hx : IsMiddleFace T.complex.faces C (F v) := ⟨h.face_mem v, hv, hne⟩
      have e := hφ (F v) (F u) hx (h.face_mem u) hvu
      have hvv : vtx (F v) = v := leftInverse_invFun h.injective v
      have huu : vtx (F u) = u := leftInverse_invFun h.injective u
      simp only [w, hvv, huu] at e
      exact e
    · rw [← pushChain_singularBoundary, ← pushChain_singularBoundary, hres0, map_zero, map_zero]
  simp only [Φ, collarHom, AddMonoidHom.comp_apply, Y] at hzero
  rw [chainRestriction_pushChain, show pushChain _ 1 c' = c from hfg] at hzero
  obtain ⟨x, hx, y, hy, hxy⟩ := AddSubgroup.mem_sup.1 ((QuotientAddGroup.eq_zero_iff c).1 hzero)
  obtain ⟨d, hd, rfl⟩ := AddSubgroup.mem_map.1 hx
  let _ : Fintype ι := Fintype.ofFinite ι
  obtain ⟨n, rfl⟩ := AddSubgroup.mem_closure_range_iff_of_fintype.1 hy
  exact ⟨n, d, hd, eq_sub_of_add_eq hxy⟩

end Canon.SmoothTriangulation

end
