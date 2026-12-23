import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Convolution.GraphPoints
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Graphs.GraphLoops
import Canon.Lemmas.SatakeTheory.Existence.Values.CoveredLocus

/-!
# Loops up to their graphs cover the loci of graphs

Families of loops have the same maps as their graphs, and points of a product of spaces of graphs
over the loci of loops come from such families locally.

## Main results

* `SatakeTheory.OneLabel.exists_loops_of_graphs`: graphs in the loci come from loops locally.
* `SatakeTheory.OneLabel.bijective_map_twoPoints`, `SatakeTheory.OneLabel.bijective_map_threePoints`:
  maps of families.
* `SatakeTheory.OneLabel.coversLocus_onePoints`, `SatakeTheory.OneLabel.coversLocus_twoPoints`,
  `SatakeTheory.OneLabel.coversLocus_threePoints`: the points that are covered.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry LanglandsStatement LanglandsSatake HopfAlgebra Opposite
open DerivedGeometry DerivedGeometry.ClosedSupport

namespace SatakeTheory.OneLabel

section Products

variable {C : Type*} [Category* C] [HasBinaryProducts C]

/-- The maps to the factors of a product of three objects. -/
theorem exists_threeFactors (A B D : C) :
    ∃ (p : (A ⨯ B) ⨯ D ⟶ A) (q : (A ⨯ B) ⨯ D ⟶ B) (r : (A ⨯ B) ⨯ D ⟶ D),
      (p = prod.fst ≫ prod.fst ∧ q = prod.fst ≫ prod.snd ∧ r = prod.snd) ∧
      (∀ {W : C} (f : W ⟶ A) (g : W ⟶ B) (h : W ⟶ D), prod.lift (prod.lift f g) h ≫ p = f ∧
        prod.lift (prod.lift f g) h ≫ q = g ∧ prod.lift (prod.lift f g) h ≫ r = h) ∧
      ∀ {W : C} {x y : W ⟶ (A ⨯ B) ⨯ D}, x ≫ p = y ≫ p → x ≫ q = y ≫ q → x ≫ r = y ≫ r → x = y :=
  ⟨prod.fst ≫ prod.fst, prod.fst ≫ prod.snd, prod.snd, ⟨rfl, rfl, rfl⟩, fun _ _ _ =>
    ⟨(prod.lift_fst_assoc _ _ _).trans (prod.lift_fst _ _),
      (prod.lift_fst_assoc _ _ _).trans (prod.lift_snd _ _), prod.lift_snd _ _⟩,
    fun hp hq hr => prod.hom_ext (prod.hom_ext ((Category.assoc _ _ _).trans (hp.trans
      (Category.assoc _ _ _).symm)) ((Category.assoc _ _ _).trans (hq.trans
        (Category.assoc _ _ _).symm))) hr⟩

end Products

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]

section Maps

variable {ρ : MatrixRealisation k H} {n : ℕ} {l : Fin (n + 1) → ℕ}
  {hl : ∀ i : Fin n, l i.succ ≤ l i.castSucc} {Y : Over (Spec (.of k))}
  {y : ∀ P : LoopGraphs ρ hl, (algSpec (.of k)).obj (op P.base) ⟶ Y}
  (hy : ∀ {P Q : LoopGraphs ρ hl} (f : P ⟶ Q),
    (algSpec (.of k)).map (LoopGraphs.Hom.base f).op ≫ y P = y Q)

/-- Points that determine the graphs have the maps of the families. -/
theorem LoopGraphs.bijective_map_points (hq : ∀ i : Fin n,
      ∃ q : Y ⟶ graphAmbient ρ (l i.succ) (l i.castSucc), ∀ P, y P ≫ q = P.graph i)
    (P Q : LoopGraphs ρ hl) : Function.Bijective ((LoopGraphs.points y hy).map : (P ⟶ Q) → _) :=
  ⟨fun _ _ h => LoopGraphs.Hom.ext (congrArg Subtype.val h), fun f => ⟨⟨f.1, fun i => by
    obtain ⟨q, hq⟩ := hq i
    rw [← hq, ← hq, ← Category.assoc]
    exact congrArg (· ≫ q) f.2⟩, rfl⟩⟩

end Maps

variable (ρ : MatrixRealisation k H)

/-- **Pairs of loops have the maps of their graphs.** -/
theorem bijective_map_twoPoints {l : Fin 3 → ℕ} (hl : ∀ i : Fin 2, l i.succ ≤ l i.castSucc)
    (P Q : (loopGraphs ρ hl).obj) : Function.Bijective ((twoPoints ρ hl).map : (P ⟶ Q) → _) :=
  LoopGraphs.bijective_map_points (fun f => ((twoPoints ρ hl).map f).2)
    (Fin.forall_fin_two.2 ⟨⟨prod.fst, fun _ => prod.lift_fst _ _⟩,
      ⟨prod.snd, fun _ => prod.lift_snd _ _⟩⟩) P Q

/-- **Triples of loops have the maps of their graphs.** -/
theorem bijective_map_threePoints {l : Fin 4 → ℕ} (hl : ∀ i : Fin 3, l i.succ ≤ l i.castSucc)
    (P Q : (loopGraphs ρ hl).obj) : Function.Bijective ((threePoints ρ hl).map : (P ⟶ Q) → _) := by
  obtain ⟨p, q, r, -, h, -⟩ := exists_threeFactors (graphAmbient ρ (l 1) (l 0))
    (graphAmbient ρ (l 2) (l 1)) (graphAmbient ρ (l 3) (l 2))
  exact LoopGraphs.bijective_map_points (fun f => ((threePoints ρ hl).map f).2)
    (Fin.forall_fin_succ.2 ⟨⟨p, fun _ => (h _ _ _).1⟩, Fin.forall_fin_two.2
      ⟨⟨q, fun _ => (h _ _ _).2.1⟩, ⟨r, fun _ => (h _ _ _).2.2⟩⟩⟩) P Q

theorem mem_tripleLocus {a b c d : ℕ}
    {p : (graphAmbient ρ c d ⨯ graphAmbient ρ b c) ⨯ graphAmbient ρ a b ⟶ graphAmbient ρ c d}
    {q : (graphAmbient ρ c d ⨯ graphAmbient ρ b c) ⨯ graphAmbient ρ a b ⟶ graphAmbient ρ b c}
    {r : (graphAmbient ρ c d ⨯ graphAmbient ρ b c) ⨯ graphAmbient ρ a b ⟶ graphAmbient ρ a b}
    (hp : p = prod.fst ≫ prod.fst) (hq : q = prod.fst ≫ prod.snd) (hr : r = prod.snd)
    (z : ((graphAmbient ρ c d ⨯ graphAmbient ρ b c) ⨯ graphAmbient ρ a b).left) :
    z ∈ tripleLocus ρ a b c d ↔ (p.left z ∈ graphLocus ρ c d ∧ q.left z ∈ graphLocus ρ b c) ∧
      r.left z ∈ graphLocus ρ a b := by
  have h₁ : z ∈ tripleLocus ρ a b c d ↔
      (prod.fst (X := graphAmbient ρ c d ⨯ graphAmbient ρ b c)).left z ∈ pairLocus ρ b c d ∧
        (prod.snd (X := graphAmbient ρ c d ⨯ graphAmbient ρ b c)).left z ∈ graphLocus ρ a b :=
    Iff.rfl
  have h₂ (w : (graphAmbient ρ c d ⨯ graphAmbient ρ b c).left) : w ∈ pairLocus ρ b c d ↔
      (prod.fst (X := graphAmbient ρ c d)).left w ∈ graphLocus ρ c d ∧
        (prod.snd (X := graphAmbient ρ c d)).left w ∈ graphLocus ρ b c :=
    Iff.rfl
  rw [h₁, h₂, hp, hq, hr, Over.comp_left, Over.comp_left, Scheme.Hom.comp_apply,
    Scheme.Hom.comp_apply]

section Cover

variable [IsAlgClosed k] [CharZero k] [ConnectedSpace (PrimeSpectrum H)] {X : Type u}
  [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] (hH : IsReductive k H)
  (P : BorelTorus k H X)

include hH P

section Families

variable {ρ : MatrixRealisation k H} {n : ℕ} {l : Fin (n + 1) → ℕ}

/-- **Graphs in the loci come from a family of loops locally.** -/
theorem exists_loops_of_graphs (hl : ∀ i : Fin n, l i.succ ≤ l i.castSucc) {R : CommAlgCat.{u} k}
    [_root_.IsReduced R]
    (x : ∀ i : Fin n, (algSpec (.of k)).obj (op R) ⟶ graphAmbient ρ (l i.succ) (l i.castSucc))
    (hx : ∀ i, Set.range (x i).left ⊆ graphLocus ρ (l i.succ) (l i.castSucc))
    (p : PrimeSpectrum R) : ∃ (L : LoopGraphs ρ hl) (m : R ⟶ L.base),
      (∀ i, (algSpec (.of k)).map m.op ≫ x i = L.graph i) ∧ m.hom.toRingHom.Smooth ∧
        p ∈ Set.range (PrimeSpectrum.comap m.hom.toRingHom) := by
  choose f hf g hg e using fun i =>
    exists_loop_of_graph hH P (Nat.add_sub_cancel' (hl i)) (x i) (hx i) p
  let F := ∏ i, f i
  let m (r : R) : R ⟶ CommAlgCat.of k (Localization.Away r) :=
    CommAlgCat.ofHom (IsScalarTower.toAlgHom k R (Localization.Away r))
  have hunit (i) (y : Submonoid.powers (f i)) :
      IsUnit (IsScalarTower.toAlgHom k R (Localization.Away F) y) := by
    obtain ⟨_, j, rfl⟩ := y
    rw [map_pow]
    exact (isUnit_of_dvd_unit (map_dvd _ (Finset.dvd_prod_of_mem f (Finset.mem_univ i)))
      (IsLocalization.Away.algebraMap_isUnit F)).pow j
  let φ (i) : CommAlgCat.of k (Localization.Away (f i)) ⟶ CommAlgCat.of k (Localization.Away F) :=
    CommAlgCat.ofHom (IsLocalization.liftAlgHom (hunit i))
  have hφ (i) : m (f i) ≫ φ i = m F :=
    CommAlgCat.hom_ext (AlgHom.ext fun r => IsLocalization.lift_eq _ r)
  refine ⟨⟨_, fun i => (DiscChange.ofUnit (φ i) 1).loops H (g i), fun i => (hg i).push (φ i)⟩,
    m F, fun i => ?_, ?_, ?_⟩
  · refine Eq.trans ?_ (map_graphPointOver (hg i) _ (φ i))
    rw [e, ← Category.assoc, ← Functor.map_comp, ← op_comp, hφ]
  · exact RingHom.smooth_algebraMap.2 (Algebra.Smooth.of_isLocalization_Away F)
  · refine (PrimeSpectrum.localization_away_comap_range (Localization.Away F) F).ge ?_
    exact fun h => (p.2.prod_mem_iff.1 h).elim fun i hi => hf i hi.2

variable {hl : ∀ i : Fin n, l i.succ ≤ l i.castSucc} {Y : Over (Spec (.of k))}
  {q : ∀ i : Fin n, Y ⟶ graphAmbient ρ (l i.succ) (l i.castSucc)}
  {y : ∀ P : LoopGraphs ρ hl, (algSpec (.of k)).obj (op P.base) ⟶ Y}
  (hy : ∀ {P Q : LoopGraphs ρ hl} (f : P ⟶ Q),
    (algSpec (.of k)).map (LoopGraphs.Hom.base f).op ≫ y P = y Q)
  (hq : ∀ P i, y P ≫ q i = P.graph i)
  (hext : ∀ {T : Over (Spec (.of k))} {f g : T ⟶ Y}, (∀ i, f ≫ q i = g ≫ q i) → f = g)
  {Z : Set Y.left} (hZ : ∀ z, z ∈ Z ↔ ∀ i, (q i).left z ∈ graphLocus ρ (l i.succ) (l i.castSucc))

include hq hext hZ

/-- Points given by the graphs cover the points over the loci. -/
theorem LoopGraphs.coversLocus_points :
    CoversLocus (LoopGraphs.points y hy) {x | pointRange x ⊆ Z} where
  mem L _ := by
    suffices h : ∀ L : LoopGraphs ρ hl, Set.range (y L).left ⊆ Z from h L
    rintro L _ ⟨t, rfl⟩
    refine (hZ _).2 fun i => ?_
    rw [← Scheme.Hom.comp_apply, ← Over.comp_left, hq]
    exact range_graphPointOver_subset hH P (L.level i) (Nat.add_sub_cancel' (hl i)).le ⟨t, rfl⟩
  exists_smooth a ha hred p := by
    have : _root_.IsReduced a.1 := hred
    obtain ⟨L, m, hm, h⟩ := exists_loops_of_graphs hH P hl (R := a.1) (fun i => a.2 ≫ q i)
      (by
        rintro i _ ⟨t, rfl⟩
        exact (hZ _).1 (ha ⟨t, rfl⟩) i) p
    exact ⟨L, ⟨m, hext fun i => (Category.assoc _ _ _).trans ((hm i).trans (hq L i).symm)⟩, h⟩

end Families

/-- **Loops cover the locus of their graphs.** -/
theorem coversLocus_onePoints {l : Fin 2 → ℕ} (hl : ∀ i : Fin 1, l i.succ ≤ l i.castSucc) :
    CoversLocus (onePoints ρ hl) {x | pointRange x ⊆ graphLocus ρ (l 1) (l 0)} where
  mem L _ := range_graphPointOver_subset hH P (LoopGraphs.level L 0)
    (Nat.add_sub_cancel' (hl 0)).le
  exists_smooth a ha hred p := by
    have : _root_.IsReduced a.1 := hred
    obtain ⟨L, m, hm, h⟩ := exists_loops_of_graphs hH P hl (R := a.1) (Fin.cons a.2 finZeroElim)
      (Fin.forall_fin_one.2 ha) p
    exact ⟨L, ⟨m, hm 0⟩, h⟩

/-- **Pairs of loops cover the locus of their graphs.** -/
theorem coversLocus_twoPoints {l : Fin 3 → ℕ} (hl : ∀ i : Fin 2, l i.succ ≤ l i.castSucc) :
    CoversLocus (twoPoints ρ hl) {x | pointRange x ⊆ pairLocus ρ (l 2) (l 1) (l 0)} :=
  LoopGraphs.coversLocus_points hH P (fun f => ((twoPoints ρ hl).map f).2)
    (q := Fin.cons prod.fst (Fin.cons prod.snd finZeroElim))
    (fun _ => Fin.forall_fin_two.2 ⟨prod.lift_fst _ _, prod.lift_snd _ _⟩)
    (fun h => prod.hom_ext (h 0) (h 1))
    fun _ => ⟨fun h => Fin.forall_fin_two.2 h, fun h => ⟨h 0, h 1⟩⟩

/-- **Triples of loops cover the locus of their graphs.** -/
theorem coversLocus_threePoints {l : Fin 4 → ℕ} (hl : ∀ i : Fin 3, l i.succ ≤ l i.castSucc) :
    CoversLocus (threePoints ρ hl)
      {x | pointRange x ⊆ tripleLocus ρ (l 3) (l 2) (l 1) (l 0)} := by
  obtain ⟨p, q, r, ⟨hp, hq, hr⟩, h, hext⟩ := exists_threeFactors (graphAmbient ρ (l 1) (l 0))
    (graphAmbient ρ (l 2) (l 1)) (graphAmbient ρ (l 3) (l 2))
  refine LoopGraphs.coversLocus_points hH P (fun f => ((threePoints ρ hl).map f).2)
    (q := Fin.cons p (Fin.cons q (Fin.cons r finZeroElim)))
    (fun L => Fin.forall_fin_succ.2 ⟨(h (L.graph 0) (L.graph 1) (L.graph 2)).1,
      Fin.forall_fin_two.2 (h (L.graph 0) (L.graph 1) (L.graph 2)).2⟩)
    (fun h => hext (h 0) (h 1) (h 2)) fun z => ?_
  exact (mem_tripleLocus ρ hp hq hr z).trans
    ⟨fun h => Fin.forall_fin_succ.2 ⟨h.1.1, Fin.forall_fin_two.2 ⟨h.1.2, h.2⟩⟩,
      fun h => ⟨⟨h 0, h 1⟩, h 2⟩⟩

end Cover

end SatakeTheory.OneLabel

end
