/-
Homotopy equivalences of the quotients of cells by their boundaries.
-/
import Canon.Lemmas.StatementNotions.KhovanovFlow.Gluing.Relation
import Canon.Lemmas.Topology.PairHomotopy

/-!
# Quotients of cells by their boundaries

Maps and homotopies of a cell that are constant on the boundary descend to the quotient of the cell
by its boundary.  So a homotopy equivalence of a cell and its boundary with another cell and its
boundary induces a homotopy equivalence of the quotients.

## Main results

* `StatementNotions.KhovanovFlow.exists_isCellQuotient`: the quotient exists.
* `StatementNotions.KhovanovFlow.IsCellQuotient.exists_lift`: maps and homotopies descend.
* `StatementNotions.KhovanovFlow.IsCellQuotient.exists_basedHomotopyEquiv`: homotopy equivalences of
  pairs.
-/

universe w v u

open Set Topology ContinuousMap
open scoped unitInterval

namespace StatementNotions.KhovanovFlow

/-- The quotient of a compact Hausdorff space by a closed subset exists, as a pointed Hausdorff
space. -/
theorem exists_isCellQuotient {K : Type v} [TopologicalSpace K] [CompactSpace K] [T2Space K]
    {B : Set K} (hB : IsClosed B) :
    ∃ (P : PointedTopCat.{max u v}) (c : K → P.right),
      T2Space P.right ∧ IsCellQuotient B P.pt c := by
  have h : IsGluing (ι := PUnit.{u + 1}) (K := fun _ => K) (fun _ => 0) (fun _ => B)
      fun _ _ _ _ => False :=
    { lt := fun _ _ _ _ h => h.elim
      mem := fun _ _ _ _ h => h.elim
      trans := fun _ _ _ _ _ _ h _ => h.elim
      eq_or := fun _ _ _ _ _ _ h _ => h.elim
      isClosed_rel := fun _ _ => isClosed_empty
      isClosed_boundary := fun _ => hB
      eventually := fun _ _ _ _ h => h.elim }
  have hc := h.isCellular
  have hpt := fun a (ha : a ∈ B) => (hc.boundary PUnit.unit a ha).resolve_right fun ⟨_, h1, _⟩ =>
    lt_irrefl _ h1
  refine ⟨.of (Quot (GlueRel (ι := PUnit.{u + 1}) (K := fun _ => K) (fun _ => B)
    fun _ _ _ _ => False)) (Quot.mk _ (.inl PUnit.unit)),
    fun a => Quot.mk _ (.inr ⟨PUnit.unit, a⟩), h.t2Space, hc.continuous PUnit.unit, ?_, ?_, ?_⟩
  · intro y hy
    obtain ⟨_, a, -, ha⟩ := hc.exists_eq y hy
    exact ⟨a, ha⟩
  · exact fun a => ⟨fun h1 => by_contra fun ha => hc.ne_pt PUnit.unit a ha h1, hpt a⟩
  · intro a ha b hab
    have hb : b ∉ B := fun hb => hc.ne_pt PUnit.unit a ha (hab.trans (hpt b hb))
    exact eq_of_heq (Sigma.mk.inj (hc.sigma_eq PUnit.unit PUnit.unit a ha b hb hab)).2

namespace IsCellQuotient

variable {K P W : Type*} [TopologicalSpace K] [TopologicalSpace P] [TopologicalSpace W] {B : Set K}
  {p : P} {c : K → P}

/-- The quotient is a quotient of the disjoint union of the cell and a point. -/
theorem isQuotientMap [CompactSpace K] [T2Space P] (hc : IsCellQuotient B p c) :
    IsQuotientMap (Sum.elim (fun _ : Unit => p) c) := by
  refine IsQuotientMap.of_compact_t2 (continuous_const.sumElim hc.continuous) fun y => ?_
  by_cases hy : y = p
  · exact ⟨Sum.inl (), hy.symm⟩
  · obtain ⟨a, ha⟩ := hc.exists_eq y hy
    exact ⟨Sum.inr a, ha⟩

/-- A homotopy of a cell that is constant on the boundary descends to the quotient. -/
theorem exists_lift [CompactSpace K] [T2Space P] (hc : IsCellQuotient B p c) (G : C(I × K, W))
    {w : W} (hG : ∀ t, ∀ a ∈ B, G (t, a) = w) :
    ∃ F : C(I × P, W), (∀ t a, F (t, c a) = G (t, a)) ∧ ∀ t, F (t, p) = w := by
  let H : C((Unit ⊕ K) × I, W) :=
    ⟨fun z => Sum.elim (fun _ : Unit × I => w) (fun z : K × I => G (z.2, z.1))
      (Homeomorph.sumProdDistrib z), by fun_prop⟩
  obtain ⟨F, hF⟩ := exists_lift_prod hc.isQuotientMap H (by
    rintro (_ | a) (_ | a') t h
    · rfl
    · exact (hG t a' ((hc.eq_iff a').1 h.symm)).symm
    · exact hG t a ((hc.eq_iff a).1 h)
    · change G (t, a) = G (t, a')
      by_cases ha : a ∈ B
      · rw [hG t a ha, hG t a' ((hc.eq_iff a').1 (h.symm.trans ((hc.eq_iff a).2 ha)))]
      · rw [hc.eq_of_eq a ha a' h])
  exact ⟨⟨fun z => F (z.2, z.1), by fun_prop⟩, fun t a => hF (Sum.inr a) t,
    fun t => hF (Sum.inl ()) t⟩

/-- A map of a cell to another cell that sends the boundary to the boundary descends to the
quotients. -/
theorem exists_map {K' P' : Type*} [TopologicalSpace K'] [TopologicalSpace P'] {B' : Set K'}
    {p' : P'} {c' : K' → P'} [CompactSpace K] [T2Space P] (hc : IsCellQuotient B p c)
    (hc' : IsCellQuotient B' p' c') (i : C(K, K')) (hi : MapsTo i B B') :
    ∃ f : BasedMap p p', ∀ a, f.1 (c a) = c' (i a) := by
  obtain ⟨F, hF, hFp⟩ := hc.exists_lift ⟨fun z => c' (i z.2), hc'.continuous.comp (by fun_prop)⟩
    fun t a ha => (hc'.eq_iff _).2 (hi ha)
  exact ⟨⟨⟨fun y => F (0, y), by fun_prop⟩, hFp 0⟩, fun a => hF 0 a⟩

/-- A homotopy of a cell that preserves the boundary descends to the quotient. -/
theorem homotopicOfPairs [CompactSpace K] [T2Space P] (hc : IsCellQuotient B p c) {k : C(K, K)}
    (h : HomotopicOfPairs k (.id K) B B) {f : C(P, P)} (hf : ∀ a, f (c a) = c (k a))
    (hfp : f p = p) : BasedHomotopic f (.id P) p p := by
  obtain ⟨H, H0, H1, HB⟩ := exists_map_of_homotopicOfPairs h
  obtain ⟨F, hF, hFp⟩ := hc.exists_lift ⟨fun z => c (H z), hc.continuous.comp (by fun_prop)⟩
    fun t a ha => (hc.eq_iff _).2 (HB t a ha)
  have hP : ∀ y, y = p ∨ ∃ a, c a = y := fun y => or_iff_not_imp_left.2 (hc.exists_eq y)
  refine homotopicOfPairs_of_map F (fun y => ?_) (fun y => ?_) ?_
  · rcases hP y with rfl | ⟨a, rfl⟩
    · rw [hFp, hfp]
    · rw [hF, hf]
      exact congrArg c (H0 a)
  · rcases hP y with rfl | ⟨a, rfl⟩
    · exact hFp 1
    · rw [hF]
      exact congrArg c (H1 a)
  · rintro t _ rfl
    exact hFp t

/-- **A homotopy equivalence of cells and their boundaries** induces a homotopy equivalence of the
quotients. -/
theorem exists_basedHomotopyEquiv {K' P' : Type*} [TopologicalSpace K'] [TopologicalSpace P']
    {B' : Set K'} {p' : P'} {c' : K' → P'} [CompactSpace K] [T2Space P] [CompactSpace K']
    [T2Space P'] (hc : IsCellQuotient B p c) (hc' : IsCellQuotient B' p' c') (i : C(K, K'))
    (hi : MapsTo i B B')
    (r : C(K', K)) (hr : MapsTo r B' B) (h : HomotopicOfPairs (r.comp i) (.id K) B B)
    (h' : HomotopicOfPairs (i.comp r) (.id K') B' B') :
    ∃ e : BasedHomotopyEquiv p p', ∀ a, e.toFun.1 (c a) = c' (i a) := by
  obtain ⟨f, hf⟩ := hc.exists_map hc' i hi
  obtain ⟨g, hg⟩ := hc'.exists_map hc r hr
  refine ⟨⟨f, g, hc.homotopicOfPairs h (fun a => ?_) ?_,
    hc'.homotopicOfPairs h' (fun a => ?_) ?_⟩, hf⟩
  · exact (congrArg g.1 (hf a)).trans (hg (i a))
  · exact (congrArg g.1 f.2).trans g.2
  · exact (congrArg f.1 (hg a)).trans (hf (r a))
  · exact (congrArg f.1 g.2).trans f.2

end IsCellQuotient

end StatementNotions.KhovanovFlow
