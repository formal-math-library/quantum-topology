import Canon.Other.Proofs.Lemmas.Manifold.CraneYetter.SolidTori
import Canon.Other.Proofs.Manifold.Triangulation.Singular
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Combinatorics.SimpleGraph.Matching

/-!
# A link which is a circle

Where the link of a set of vertices is a connected graph with two neighbours at each vertex, it
is a polygon, and so a circle.

A triangle with such a link has a solid torus over it.

## Main results

* `Canon.CraneYetter.exists_triangleTorusHomeomorph`: the part over the triangle is a solid torus;
* `Canon.CraneYetter.exists_cyclic_enumeration`: such a graph runs once round;
* `Canon.CraneYetter.exists_linkSetMap`: the realisation of such a link is a circle.
-/

open Set

noncomputable section

namespace Canon.CraneYetter

/-- A connected finite graph with two neighbours at each vertex runs once round a cycle. -/
theorem exists_cyclic_enumeration {W : Type*} [Finite W] {G : SimpleGraph W}
    (hconn : G.Connected) (h2 : ∀ x, (G.neighborSet x).ncard = 2) :
    ∃ n : ℕ, 3 ≤ n ∧ ∃ f : ℕ → W, Set.InjOn f (Iio n) ∧ f n = f 0 ∧
      (∀ x, ∃ k < n, f k = x) ∧ (∀ k < n, G.Adj (f k) (f (k + 1))) ∧
      ∀ a b, G.Adj a b → ∃ k < n, s(f k, f (k + 1)) = s(a, b) := by
  have hG : G.IsCycles := fun x _ => h2 x
  obtain ⟨v⟩ := hconn.nonempty
  obtain ⟨p, hp, hverts⟩ := hG.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp
    (c := G.connectedComponentMk v) rfl (Set.nonempty_of_ncard_ne_zero (by simp [h2]))
  have hmem : ∀ x, x ∈ p.toSubgraph.verts := fun x => by
    rw [hverts]
    exact (SimpleGraph.ConnectedComponent.eq.2 (hconn x v))
  have h3 := hp.three_le_length
  refine ⟨p.length, h3, p.getVert, fun i hi j hj hij => ?_, by simp, fun x => ?_,
    fun k hk => p.adj_getVert_succ hk, fun a b hab => ?_⟩
  · exact hp.getVert_injOn' (show i ≤ p.length - 1 by simp only [mem_Iio] at hi; omega)
      (show j ≤ p.length - 1 by simp only [mem_Iio] at hj; omega) hij
  · obtain ⟨k, hk, hkl⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.1
      ((p.mem_verts_toSubgraph).1 (hmem x))
    rcases hkl.lt_or_eq with hlt | heq
    · exact ⟨k, hlt, hk⟩
    · exact ⟨0, by omega, by rw [← hk, heq]; simp⟩
  · have : G.LocallyFinite := fun _ => Fintype.ofFinite _
    obtain ⟨k, hk, hkl⟩ := (SimpleGraph.Walk.toSubgraph_adj_iff p).1
      ((hp.adj_toSubgraph_iff_of_isCycles hG (hmem a) b).2 hab)
    exact ⟨k, hkl, hk⟩

/-- The polygon through the vertices in turn. -/
private def polygon {V : Type*} [DecidableEq V] (n : ℕ) (f : ℕ → V) (x : AddCircle (n : ℝ)) :
    V → ℝ :=
  fun v => ∑ k ∈ Finset.range n,
    if f k = v then max 0 (1 - ‖x - ((k : ℝ) : AddCircle (n : ℝ))‖) else 0

/-- Between two corners the polygon is the segment joining them. -/
private theorem polygon_apply {V : Type*} [DecidableEq V] {n : ℕ} (hn : 3 ≤ n) {f : ℕ → V}
    (hper : f n = f 0) {k : ℕ} (hk : k < n) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (v : V) :
    polygon n f (((k : ℝ) + t : ℝ) : AddCircle (n : ℝ)) v =
      (if f k = v then 1 - t else 0) + if f (k + 1) = v then t else 0 := by
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hnn : (3 : ℝ) ≤ n := by exact_mod_cast hn
  let k' := if k + 1 = n then 0 else k + 1
  have hk' : k' < n := by simp only [k']; split <;> omega
  have hkk' : k ≠ k' := by simp only [k']; split <;> omega
  have hcast : ((k' : ℝ) : AddCircle (n : ℝ)) = (((k + 1 : ℕ) : ℝ) : AddCircle (n : ℝ)) := by
    simp only [k']
    split_ifs with h
    · rw [h]; simp [AddCircle.coe_period]
    · rfl
  have hf' : f k' = f (k + 1) := by
    simp only [k']
    split_ifs with h
    · rw [h, hper]
    · rfl
  have hnorm : ∀ y : ℝ, |y| ≤ 1 → ‖(y : AddCircle (n : ℝ))‖ = |y| := fun y hy =>
    (AddCircle.norm_coe_eq_abs_iff _ hn0).2
      (by rw [abs_of_pos (by positivity : (0 : ℝ) < n)]; linarith)
  have hA : ‖(((k : ℝ) + t : ℝ) : AddCircle (n : ℝ)) - ((k : ℝ) : AddCircle (n : ℝ))‖ = t := by
    rw [← AddCircle.coe_sub, add_sub_cancel_left, hnorm t (abs_le.2 ⟨by linarith, ht1⟩),
      abs_of_nonneg ht0]
  have hB : ‖(((k : ℝ) + t : ℝ) : AddCircle (n : ℝ)) - ((k' : ℝ) : AddCircle (n : ℝ))‖ = 1 - t := by
    rw [hcast, ← AddCircle.coe_sub, Nat.cast_add, Nat.cast_one, add_sub_add_left_eq_sub,
      hnorm _ (abs_le.2 ⟨by linarith, by linarith⟩), abs_of_nonpos (by linarith), neg_sub]
  rw [polygon, ← Finset.sum_subset
    (s₁ := {k, k'}) (by simp [Finset.insert_subset_iff, hk, hk']) fun j hj hj' => ?_,
    Finset.sum_pair hkk', hA, hB, hf']
  · rw [max_eq_right (by linarith), sub_sub_cancel, max_eq_right ht0]
  · simp only [Finset.mem_range] at hj
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj'
    split_ifs with hjv
    · refine max_eq_left (sub_nonpos.2 ?_)
      rw [← AddCircle.coe_sub, AddCircle.norm_eq]
      set m : ℤ := round ((n : ℝ)⁻¹ * ((k : ℝ) + t - j))
      set D : ℤ := (j : ℤ) - k + m * n with hD
      have hDr : (k : ℝ) + t - j - m * n = t - D := by simp [hD]; ring
      rw [hDr]
      have hD01 : D ≤ -1 ∨ 2 ≤ D := by
        by_contra hc
        simp only [not_or, not_le] at hc
        rcases (show m ≤ -2 ∨ m = -1 ∨ m = 0 ∨ m = 1 ∨ 2 ≤ m by omega) with h | h | h | h | h
        · nlinarith
        · simp only [k'] at hj'; rw [h] at hD; split at hj' <;> omega
        · simp only [k'] at hj'; rw [h] at hD; split at hj' <;> omega
        · simp only [k'] at hj'; rw [h] at hD; split at hj' <;> omega
        · nlinarith
      rcases hD01 with h | h
      · have : (D : ℝ) ≤ -1 := by exact_mod_cast h
        exact le_abs.2 (Or.inl (by linarith))
      · have : (2 : ℝ) ≤ D := by exact_mod_cast h
        exact le_abs.2 (Or.inr (by linarith))
    · rfl

/-- The realisation of a link which is a connected graph with two neighbours at each vertex is a
circle. -/
theorem exists_linkSetMap {V : Type*} [DecidableEq V] [Fintype V]
    (K : AbstractSimplicialComplex V) (s : Finset V)
    (hdim : ∀ f ∈ K.faces, s ⊆ f → f.card ≤ s.card + 2)
    (hconn : (SimplicialComplex.linkGraph K s).Connected)
    (h2 : ∀ x, ((SimplicialComplex.linkGraph K s).neighborSet x).ncard = 2) :
    ∃ φ : Circle → V → ℝ, Continuous φ ∧ Function.Injective φ ∧ range φ = linkSet K s := by
  obtain ⟨n, hn, g, hginj, hgn, hgsurj, hgadj, hgedge⟩ := exists_cyclic_enumeration hconn h2
  let f : ℕ → V := fun k => (g k).1
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have : Fact (0 < (n : ℝ)) := ⟨by positivity⟩
  have hcov : ∀ x : AddCircle (n : ℝ), ∃ k < n, ∃ t : ℝ, 0 ≤ t ∧ t < 1 ∧
      x = (((k : ℝ) + t : ℝ) : AddCircle (n : ℝ)) := fun x => by
    obtain ⟨y, hy, rfl⟩ : ∃ y ∈ Ico (0 : ℝ) n, (y : AddCircle (n : ℝ)) = x :=
      ⟨(AddCircle.equivIco (n : ℝ) 0 x).1, by simpa using (AddCircle.equivIco (n : ℝ) 0 x).2,
        AddCircle.coe_equivIco⟩
    refine ⟨⌊y⌋₊, (Nat.floor_lt hy.1).2 hy.2, y - ⌊y⌋₊, by linarith [Nat.floor_le hy.1],
      by linarith [Nat.lt_floor_add_one y], by rw [add_sub_cancel]⟩
  have happ : ∀ {k}, k < n → ∀ {t : ℝ}, 0 ≤ t → t ≤ 1 → ∀ v,
      polygon n f (((k : ℝ) + t : ℝ) : AddCircle (n : ℝ)) v =
        (if f k = v then 1 - t else 0) + if f (k + 1) = v then t else 0 :=
    fun hk _ h0 h1 => polygon_apply hn (congrArg Subtype.val hgn) hk h0 h1
  have hne : ∀ {k}, k < n → f k ≠ f (k + 1) := fun hk h => (hgadj _ hk).ne (Subtype.ext h)
  let e := (AddCircle.homeomorphCircle (T := (n : ℝ)) hn0).symm
  have hcont : Continuous (polygon n f) := by
    refine continuous_pi fun v => continuous_finsetSum _ fun k _ => ?_
    split_ifs
    · exact continuous_const.max (continuous_const.sub (continuous_id.sub continuous_const).norm)
    · exact continuous_const
  have hinj : Function.Injective (polygon n f) := fun x y h => by
    obtain ⟨k, hk, t, ht0, ht1, rfl⟩ := hcov x
    obtain ⟨l, hl, u, hu0, hu1, rfl⟩ := hcov y
    have ek := congrFun h (f k)
    have el := congrFun h (f l)
    have ek' := congrFun h (f (k + 1))
    have el' := congrFun h (f (l + 1))
    rw [happ hk ht0 ht1.le, happ hl hu0 hu1.le] at ek el ek' el'
    simp only [hne hk, hne hl, (hne hk).symm, (hne hl).symm, if_true, if_false, add_zero,
      zero_add] at ek el ek' el'
    have idx : ∀ {i j}, i < n → j < n → f i = f j → i = j := fun hi hj hij =>
      hginj hi hj (Subtype.ext hij)
    have nxt : ∀ {i j}, i < n → j < n → f (i + 1) = f j → i + 1 = j ∨ (i + 1 = n ∧ j = 0) := by
      intro i j hi hj hij
      rcases (show i + 1 < n ∨ i + 1 = n by omega) with h | h
      · exact Or.inl (idx h hj hij)
      · refine Or.inr ⟨h, (idx (by omega) hj ?_).symm⟩
        show (g 0).1 = f j
        rw [← hgn, ← h]
        exact hij
    by_cases h1 : f l = f k
    · obtain rfl := idx hl hk h1
      simp only [(hne hl).symm, if_true, if_false, add_zero] at ek
      rw [show t = u by linarith]
    · rw [if_neg h1] at ek
      rw [if_neg (Ne.symm h1)] at el
      by_cases h3 : f (l + 1) = f k <;> by_cases h4 : f (k + 1) = f l
      · rcases nxt hl hk h3 with e₁ | e₁ <;> rcases nxt hk hl h4 with e₂ | e₂ <;> omega
      · rw [if_neg h4] at el; linarith
      · rw [if_neg h3] at ek; linarith
      · rw [if_neg h3] at ek; linarith
  refine ⟨polygon n f ∘ e, hcont.comp e.continuous, hinj.comp e.injective, ?_⟩
  rw [range_comp, e.surjective.range_eq, image_univ]
  ext w
  constructor
  · rintro ⟨x, rfl⟩
    obtain ⟨k, hk, t, ht0, ht1, rfl⟩ := hcov x
    have hin : ∀ i, f i ∉ s ∧ insert (f i) s ∈ K.faces := fun i => (g i).2
    have hface : insert (f k) (insert (f (k + 1)) s) ∈ K.faces := by
      have := hgadj k hk
      rw [SimplicialComplex.linkGraph, SimpleGraph.fromRel_adj] at this
      exact this.2.elim id fun h => by rwa [Finset.insert_comm] at h
    refine ⟨⟨fun v => ?_, ?_⟩, fun v hv => ?_, _, hface, fun v hv => ?_, fun v hv => ?_⟩
    · rw [happ hk ht0 ht1.le]
      split_ifs <;> linarith
    · simp only [happ hk ht0 ht1.le, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ,
        if_true]
      ring
    · rw [happ hk ht0 ht1.le, if_neg fun h : f k = v => (hin k).1 (h ▸ hv),
        if_neg fun h : f (k + 1) = v => (hin (k + 1)).1 (h ▸ hv), add_zero]
    · simp [hv]
    · simp only [Finset.mem_insert, not_or] at hv
      rw [happ hk ht0 ht1.le, if_neg (Ne.symm hv.1), if_neg (Ne.symm hv.2.1), add_zero]
  · rintro ⟨⟨hnn, hone⟩, hzs, F, hF, hsF, hzF⟩
    have hsupp : ∀ v, v ∉ F \ s → w v = 0 := fun v hv => by
      by_cases h : v ∈ s
      · exact hzs v h
      · exact hzF v fun h' => hv (Finset.mem_sdiff.2 ⟨h', h⟩)
    have hsum : ∑ v ∈ F \ s, w v = 1 := by
      rw [← hone]; exact Finset.sum_subset (Finset.subset_univ _) fun v _ hv => hsupp v hv
    have hmem : ∀ v ∈ F \ s, v ∈ SimplicialComplex.linkVertices K s := fun v hv =>
      ⟨(Finset.mem_sdiff.1 hv).2, (K.isRelLowerSet_faces hF).2
        (Finset.insert_subset (Finset.mem_sdiff.1 hv).1 hsF) (Finset.insert_nonempty _ _)⟩
    have hcard : (F \ s).card ≤ 2 := by
      rw [Finset.card_sdiff_of_subset hsF]
      have := hdim F hF hsF
      omega
    have hpos : 0 < (F \ s).card := Finset.card_pos.2 (Finset.nonempty_of_sum_ne_zero
      (by rw [hsum]; exact one_ne_zero))
    rcases (show (F \ s).card = 1 ∨ (F \ s).card = 2 by omega) with hc | hc
    · obtain ⟨a, ha⟩ := Finset.card_eq_one.1 hc
      obtain ⟨k, hk, hka⟩ := hgsurj ⟨a, hmem a (by simp [ha])⟩
      have hfa : f k = a := congrArg Subtype.val hka
      refine ⟨(((k : ℝ) + 0 : ℝ) : AddCircle (n : ℝ)), funext fun v => ?_⟩
      rw [happ hk le_rfl zero_le_one, hfa]
      rw [ha, Finset.sum_singleton] at hsum
      by_cases hv : a = v
      · subst hv; simp [hsum]
      · rw [if_neg hv, hsupp v (by simp [ha, Ne.symm hv])]; simp
    · obtain ⟨a, b, hab, hFs⟩ := Finset.card_eq_two.1 hc
      have ha : a ∈ F \ s := by simp [hFs]
      have hb : b ∈ F \ s := by simp [hFs]
      have hadj : (SimplicialComplex.linkGraph K s).Adj ⟨a, hmem a ha⟩ ⟨b, hmem b hb⟩ := by
        rw [SimplicialComplex.linkGraph, SimpleGraph.fromRel_adj]
        exact ⟨fun h => hab (congrArg Subtype.val h), Or.inl ((K.isRelLowerSet_faces hF).2
          (Finset.insert_subset (Finset.mem_sdiff.1 ha).1
            (Finset.insert_subset (Finset.mem_sdiff.1 hb).1 hsF)) (Finset.insert_nonempty _ _))⟩
      obtain ⟨k, hk, hkab⟩ := hgedge _ _ hadj
      have hpair : ({f k, f (k + 1)} : Finset V) = {a, b} := by
        rcases Sym2.eq_iff.1 hkab with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
          simp only [f, h1, h2, Finset.pair_comm b a]
      rw [hFs, ← hpair, Finset.sum_pair (hne hk)] at hsum
      refine ⟨(((k : ℝ) + w (f (k + 1)) : ℝ) : AddCircle (n : ℝ)), funext fun v => ?_⟩
      rw [happ hk (hnn _) (by linarith [hnn (f k)])]
      by_cases h1 : f k = v
      · subst h1
        rw [if_pos rfl, if_neg (hne hk).symm]
        linarith
      by_cases h2 : f (k + 1) = v
      · subst h2
        rw [if_neg h1, if_pos rfl, zero_add]
      · rw [if_neg h1, if_neg h2, hsupp v (by rw [hFs, ← hpair]; simp [Ne.symm h1, Ne.symm h2]),
          add_zero]

/-- Over a triangle with a circle as link lies a solid torus: a circle of meridional angles times
a disc, whose boundary is where the drop is exactly `d`. -/
theorem exists_triangleTorusHomeomorph {V : Type*} [DecidableEq V] [Fintype V]
    (K : AbstractSimplicialComplex V) {p : Fin 3 → V} (hp : Function.Injective p) {c d : ℝ}
    (hdim : ∀ f ∈ K.faces, Finset.univ.image p ⊆ f → f.card ≤ 5)
    (hconn : (SimplicialComplex.linkGraph K (Finset.univ.image p)).Connected)
    (h2 : ∀ x, ((SimplicialComplex.linkGraph K (Finset.univ.image p)).neighborSet x).ncard = 2)
    (hV : 4 ≤ Fintype.card V) (hc : 0 < c) (hd : 0 < d) (hcd : c + 3 * d < 1) :
    ∃ σ : Circle × Metric.closedBall (0 : ℂ) 1 ≃ₜ triangleTorus K c d (Finset.univ.image p),
      (∀ θ z, drop (σ (θ, z)).1 = d ↔ ‖(z : ℂ)‖ = 1) ∧
      ∀ θ z, meridian p (σ (θ, z)).1 = θ := by
  have hs : (Finset.univ.image p).card = 3 := by simp [Finset.card_image_of_injective _ hp]
  obtain ⟨ρ, hρc, hρr, hρm⟩ := exists_offsetRingMap c hp hc
  have hρi : Function.Injective ρ := fun θ θ' h => by rw [← hρm θ, ← hρm θ', h]
  obtain ⟨φ, hφc, hφi, hφr⟩ := exists_linkSetMap K _ (by rw [hs]; exact hdim) hconn h2
  obtain ⟨σ, hσc, hσi, hσr, hrim, hmer⟩ :=
    exists_triangleTorusMap K _ c d hs hd hcd hρc hρi hρr hφc hφi hφr
  let e := (hσc.isClosedEmbedding hσi).isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hσr)
  refine ⟨e, fun θ z =>
    (drop_eq_iff_of_mem_triangleTorus hs hV hd.le (e (θ, z)).2).trans (hrim θ z), fun θ z => ?_⟩
  refine .trans ?_ (hρm θ)
  show meridian p (σ (θ, z)) = meridian p (ρ θ)
  have h := fun i j => hmer θ z (p i) (by simp) (p j) (by simp)
  rw [meridian, meridian]
  refine congrArg (fun T : ℂ => Circle.exp T.arg) (Complex.ext ?_ ?_)
  · simp only [triangleVector]; linarith [h 0 1, h 0 2]
  · simp only [triangleVector, h 1 2]

end Canon.CraneYetter

end
