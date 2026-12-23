/-
The boundary tori at the rims of a band.
-/
import Canon.Manifold3.TorusDecomposition.Proofs.Annulus.Complementary
import Canon.Manifold3.TorusDecomposition.Proofs.Annulus.Cut

/-!
# The boundary tori at the rims of a band

After a band is narrowed the boundary tori at its rims are cut by it into two annuli, which run
from side circles of the rims to side circles of the rims.

## Main results

* `NormalSurfaces.AnnulusCut.exists_outerAnnuli`: the two annuli and how they match the four
  circles.
-/

noncomputable section

open Set Function Topology
open scoped unitInterval

namespace NormalSurfaces.AnnulusCut

variable {X : Type} [TopologicalSpace X] {c : (Circle × I) × ℝ → X}

/-- The circle of a band over the rim `i` at the height `s`. -/
abbrev corner (c : (Circle × I) × ℝ → X) (i : I) (s : ℝ) : Set X := range fun z => c ((z, i), s)

/-- The boundary components at the two rims of a band. -/
abbrev rimTori (c : (Circle × I) × ℝ → X) : Set X :=
  connectedComponentIn (Canon.manifoldBoundary 3 X) (c ((1, 0), 0)) ∪
    connectedComponentIn (Canon.manifoldBoundary 3 X) (c ((1, 1), 0))

private def endOf (b : Bool) : I := bif b then 1 else 0

private theorem endOf_injective : Injective endOf := by
  intro a b h
  cases a <;> cases b <;> simp_all [endOf]

private theorem exists_endOf {t : I} (h : t = 0 ∨ t = 1) : ∃ b, endOf b = t := by
  rcases h with rfl | rfl
  exacts [⟨false, rfl⟩, ⟨true, rfl⟩]

/-- A band meets one boundary torus in open strips about the rims that lie in it. -/
private theorem exists_rimEmbedding (hc : IsBand c) {x : X} {ι : Type}
    [TopologicalSpace ι] [DiscreteTopology ι] [Finite ι] (rim : ι → Bool) (hrim : Injective rim)
    (hι : ∀ b, c ((1, endOf b), 0) ∈ connectedComponentIn (Canon.manifoldBoundary 3 X) x ↔
      b ∈ range rim) :
    (∀ q, c q ∈ connectedComponentIn (Canon.manifoldBoundary 3 X) x →
      ∃ i, endOf (rim i) = q.1.2) ∧
    ∃ j₀ : ι × (Circle × ℝ) → connectedComponentIn (Canon.manifoldBoundary 3 X) x,
      IsOpenEmbedding j₀ ∧ ∀ q, (j₀ q : X) = c ((q.2.1, endOf (rim q.1)), q.2.2) := by
  set T := connectedComponentIn (Canon.manifoldBoundary 3 X) x
  have hline : ∀ b z s, c ((z, endOf b), s) ∈ T ↔ c ((1, endOf b), 0) ∈ T := fun b z s => by
    have hp : IsPreconnected (range fun w : Circle × ℝ => c ((w.1, endOf b), w.2)) :=
      isPreconnected_range (hc.isOpenEmbedding.continuous.comp (by fun_prop))
    have hsub : (range fun w : Circle × ℝ => c ((w.1, endOf b), w.2)) ⊆
        Canon.manifoldBoundary 3 X := range_subset_iff.2 fun w =>
      (hc.mem_boundary _).2 (by cases b <;> simp [endOf])
    constructor <;> intro h <;>
      · show _ ∈ connectedComponentIn _ x
        rw [connectedComponentIn_eq h]
        first
        | exact hp.subset_connectedComponentIn ⟨(z, s), rfl⟩ hsub ⟨(1, 0), rfl⟩
        | exact hp.subset_connectedComponentIn ⟨(1, 0), rfl⟩ hsub ⟨(z, s), rfl⟩
  have hTband : ∀ q, c q ∈ T → ∃ i, endOf (rim i) = q.1.2 := fun ⟨⟨z, t⟩, s⟩ h => by
    obtain ⟨b, rfl⟩ := exists_endOf ((hc.mem_boundary _).1 (connectedComponentIn_subset _ _ h))
    obtain ⟨i, rfl⟩ := (hι b).1 ((hline b z s).1 h)
    exact ⟨i, rfl⟩
  have hmem : ∀ i z s, c ((z, endOf (rim i)), s) ∈ T := fun i z s =>
    (hline _ z s).2 ((hι _).2 ⟨i, rfl⟩)
  let j₀ : ι × (Circle × ℝ) → T := fun q => ⟨c ((q.2.1, endOf (rim q.1)), q.2.2), hmem _ _ _⟩
  have hend : IsClosedEmbedding fun i => endOf (rim i) :=
    continuous_of_discreteTopology.isClosedEmbedding (endOf_injective.comp hrim)
  let R : ι × (Circle × ℝ) ≃ₜ (Circle × ι) × ℝ :=
    (Homeomorph.prodAssoc ι Circle ℝ).symm.trans
      ((Homeomorph.prodComm ι Circle).prodCongr (Homeomorph.refl ℝ))
  have hemb : IsEmbedding fun q : ι × (Circle × ℝ) => c ((q.2.1, endOf (rim q.1)), q.2.2) :=
    hc.isOpenEmbedding.isEmbedding.comp
      (((IsEmbedding.id.prodMap hend.isEmbedding).prodMap IsEmbedding.id).comp R.isEmbedding)
  have hj₀ : IsOpenEmbedding j₀ := by
    refine ⟨hemb.codRestrict _ fun q => hmem q.1 q.2.1 q.2.2, ?_⟩
    have : range j₀ = Subtype.val ⁻¹' range c := by
      ext ⟨y, hy⟩
      constructor
      · rintro ⟨q, hq⟩
        exact ⟨_, congrArg Subtype.val hq⟩
      · rintro ⟨⟨⟨z, t⟩, s⟩, rfl⟩
        obtain ⟨i, hi⟩ := hTband _ hy
        exact ⟨(i, (z, s)), Subtype.ext (by simp [j₀, hi])⟩
    rw [this]
    exact hc.isOpenEmbedding.isOpen_range.preimage continuous_subtype_val
  exact ⟨hTband, j₀, hj₀, fun _ => rfl⟩

/-- The annuli that a narrowed band leaves of one boundary torus. -/
private theorem exists_torusAnnuli (hc : IsBand c) {x : X}
    (e : connectedComponentIn (Canon.manifoldBoundary 3 X) x ≃ₜ Circle × Circle) {ι : Type}
    [TopologicalSpace ι] [DiscreteTopology ι] [Finite ι] [Nonempty ι] (rim : ι → Bool)
    (hrim : Injective rim)
    (hι : ∀ b, c ((1, endOf b), 0) ∈ connectedComponentIn (Canon.manifoldBoundary 3 X) x ↔
      b ∈ range rim)
    (hn : ∀ b, ¬ ContinuousMap.Nullhomotopic
      (⟨fun z => c ((z, endOf b), 0), hc.isOpenEmbedding.continuous.comp (by fun_prop)⟩ :
        C(Circle, X))) :
    ∃ (next : ι ≃ ι) (ε : ι → ℝ) (G : ι → C(Circle × I, X)),
      (∀ i, ε i = 1 ∨ ε i = -1) ∧ (∀ i, Injective (G i)) ∧
      (Pairwise fun i k => Disjoint (range (G i)) (range (G k))) ∧
      ⋃ i, range (G i) = connectedComponentIn (Canon.manifoldBoundary 3 X) x ∩
        cut (fun q => c (q.1, 1 / 4 * q.2)) ∧
      (∀ i, circleAt (G i) 0 = corner (fun q => c (q.1, 1 / 4 * q.2)) (endOf (rim i)) (ε i)) ∧
      (∀ i, circleAt (G i) 1 =
        corner (fun q => c (q.1, 1 / 4 * q.2)) (endOf (rim (next i))) (-ε (next i))) ∧
      ((∀ i k : ι, i = k) ∨ ∀ i, next i ≠ i) := by
  set T := connectedComponentIn (Canon.manifoldBoundary 3 X) x
  obtain ⟨hTband, j₀, hj₀, hj₀v⟩ := exists_rimEmbedding hc rim hrim hι
  let core : ι → C(Circle, Canon.Torus) := fun i => ⟨fun z => e (j₀ (i, (z, 0))), by
    have := hj₀.continuous; fun_prop⟩
  let back : C(Canon.Torus, X) := ⟨fun y => (e.symm y : X), by fun_prop⟩
  obtain ⟨next, ε, G, hε, hGi, hGd, hGU, hG0, hG1, hor⟩ :=
    exists_complementaryAnnuli (j := e ∘ j₀) (e.isOpenEmbedding.comp hj₀) core (fun _ _ => rfl)
      fun i h => hn (rim i) (by
        convert h.comp_right back using 1
        ext z
        simp [back, core, hj₀v])
  have hback : Injective back := fun y y' h => e.symm.injective (Subtype.ext h)
  refine ⟨next, ε, fun i => back.comp (G i), hε, fun i => hback.comp (hGi i), fun i k h => ?_, ?_,
    fun i => ?_, fun i => ?_, hor⟩
  · show Disjoint (range (back ∘ G i)) (range (back ∘ G k))
    rw [range_comp, range_comp]
    exact (disjoint_image_iff hback).2 (hGd h)
  · rw [show ⋃ i, range (back.comp (G i)) = back '' ⋃ i, range (G i) by
      rw [image_iUnion]; exact iUnion_congr fun i => range_comp back (G i), hGU]
    ext y
    constructor
    · rintro ⟨w, hw, rfl⟩
      refine ⟨(e.symm w).2, ?_⟩
      rintro ⟨⟨⟨z, t⟩, s⟩, hs, hq⟩
      obtain ⟨i, hi⟩ := hTband ((z, t), 1 / 4 * s)
        (by
          rw [show c ((z, t), 1 / 4 * s) = (e.symm w : X) from hq]
          exact (e.symm w).2)
      obtain rfl : endOf (rim i) = t := hi
      refine hw ⟨(i, (z, 1 / 4 * s)), ?_, ?_⟩
      · show |1 / 4 * s| < 1 / 4
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
        linarith [show |s| < 1 from hs]
      · exact (congrArg e (Subtype.ext ((hj₀v _).trans hq) : j₀ _ = e.symm w)).trans
          (e.apply_symm_apply w)
    · rintro ⟨hyT, hy⟩
      refine ⟨e ⟨y, hyT⟩, ?_, by simp [back]⟩
      rintro ⟨⟨i, z, s⟩, hs, hq⟩
      refine hy ⟨((z, endOf (rim i)), 4 * s), ?_, ?_⟩
      · show |4 * s| < 1
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
        linarith [show |s| < 1 / 4 from hs]
      · show c ((z, endOf (rim i)), 1 / 4 * (4 * s)) = y
        rw [show (1 / 4 : ℝ) * (4 * s) = s by ring]
        exact (hj₀v _).symm.trans (congrArg Subtype.val (e.injective hq))
  · show range (back ∘ fun z => G i (z, 0)) = _
    rw [range_comp, show range (fun z => G i (z, 0)) = _ from hG0 i, ← range_comp]
    refine congrArg range (funext fun z => ?_)
    simp [back, hj₀v, div_eq_inv_mul]
  · show range (back ∘ fun z => G i (z, 1)) = _
    rw [range_comp, show range (fun z => G i (z, 1)) = _ from hG1 i, ← range_comp]
    refine congrArg range (funext fun z => ?_)
    simp [back, hj₀v, div_eq_inv_mul]

/-- **The boundary tori at the rims of a band, cut by a narrower band**, are two annuli.  Named
by rim and side, the first starts at `(0, +)`; the circles match in one of three ways. -/
theorem exists_outerAnnuli (hc : IsBand c)
    (htori : ∀ i : I, i = 0 ∨ i = 1 →
      Nonempty (connectedComponentIn (Canon.manifoldBoundary 3 X) (c ((1, i), 0)) ≃ₜ
        Circle × Circle))
    (hn : ∀ i : I, i = 0 ∨ i = 1 → ¬ ContinuousMap.Nullhomotopic
      (⟨fun z => c ((z, i), 0), hc.isOpenEmbedding.continuous.comp (by fun_prop)⟩ :
        C(Circle, X))) :
    ∃ c' : (Circle × I) × ℝ → X, IsBand c' ∧ (∀ p, c' (p, 0) = c (p, 0)) ∧
      ∃ G H : C(Circle × I, X), Injective G ∧ Injective H ∧ Disjoint (range G) (range H) ∧
        range G ∪ range H = rimTori c' ∩ cut c' ∧ circleAt G 0 = corner c' 0 1 ∧
        (circleAt G 1 = corner c' 0 (-1) ∧ circleAt H 0 = corner c' 1 1 ∧
            circleAt H 1 = corner c' 1 (-1) ∨
          circleAt G 1 = corner c' 1 (-1) ∧ circleAt H 0 = corner c' 1 1 ∧
            circleAt H 1 = corner c' 0 (-1) ∨
          circleAt G 1 = corner c' 1 1 ∧ circleAt H 0 = corner c' 0 (-1) ∧
            circleAt H 1 = corner c' 1 (-1)) := by
  refine ⟨fun q => c (q.1, 1 / 4 * q.2), hc.scale (by norm_num), fun p => by simp, ?_⟩
  set c' : (Circle × I) × ℝ → X := fun q => c (q.1, 1 / 4 * q.2)
  have hn' : ∀ b, ¬ ContinuousMap.Nullhomotopic (⟨fun z => c ((z, endOf b), 0),
      hc.isOpenEmbedding.continuous.comp (by fun_prop)⟩ : C(Circle, X)) := fun b =>
    hn _ (by cases b <;> simp [endOf])
  have hb0 : ∀ b, c ((1, endOf b), 0) ∈ Canon.manifoldBoundary 3 X := fun b =>
    (hc.mem_boundary _).2 (by cases b <;> simp [endOf])
  set T := fun b => connectedComponentIn (Canon.manifoldBoundary 3 X) (c ((1, endOf b), 0))
  have hrims : rimTori c' = T false ∪ T true := by simp [rimTori, c', T, endOf]
  by_cases hT : T false = T true
  · -- both rims on one torus
    obtain ⟨e⟩ := htori (endOf false) (.inl rfl)
    obtain ⟨next, ε, G, hε, hGi, hGd, hGU, hG0, hG1, hor⟩ := exists_torusAnnuli hc e (ι := Bool)
      id injective_id (fun b => iff_of_true (by
        cases b
        · exact mem_connectedComponentIn (hb0 _)
        · show _ ∈ T false
          rw [hT]
          exact mem_connectedComponentIn (hb0 _)) (mem_range_self b)) hn'
    have hnext : ∀ b, next b = !b := fun b =>
      Bool.eq_not.2 ((hor.resolve_left fun h => Bool.false_ne_true (h false true)) b)
    have hU : range (G false) ∪ range (G true) = rimTori c' ∩ cut c' := by
      rw [hrims, ← hT, union_self, ← hGU]
      ext y
      simp only [mem_iUnion, Bool.exists_bool, mem_union]
    have hd : Disjoint (range (G false)) (range (G true)) := hGd Bool.false_ne_true
    have he0 : endOf false = 0 := rfl
    have he1 : endOf true = 1 := rfl
    obtain ⟨R₀, hR₀r, -, hR₀0, hR₀1, hR₀i⟩ := exists_reverse (G false)
    obtain ⟨R₁, hR₁r, -, hR₁0, hR₁1, hR₁i⟩ := exists_reverse (G true)
    have h00 : circleAt (G false) 0 = corner c' 0 (ε false) := hG0 false
    have h01 : circleAt (G false) 1 = corner c' 1 (-ε true) :=
      (hG1 false).trans (by rw [hnext]; rfl)
    have h10 : circleAt (G true) 0 = corner c' 1 (ε true) := hG0 true
    have h11 : circleAt (G true) 1 = corner c' 0 (-ε false) :=
      (hG1 true).trans (by rw [hnext]; rfl)
    rcases hε false with hA | hA <;> rcases hε true with hB | hB <;>
      simp only [hA, hB, neg_neg] at h00 h01 h10 h11
    · exact ⟨G false, G true, hGi _, hGi _, hd, hU, h00, .inr (.inl ⟨h01, h10, h11⟩)⟩
    · exact ⟨G false, R₁, hGi _, hR₁i (hGi _), hR₁r ▸ hd, hR₁r ▸ hU, h00,
        .inr (.inr ⟨h01, hR₁0.trans h11, hR₁1.trans h10⟩)⟩
    · exact ⟨R₁, G false, hR₁i (hGi _), hGi _, hR₁r ▸ hd.symm, hR₁r ▸ (union_comm _ _).trans hU,
        hR₁0.trans h11, .inr (.inr ⟨hR₁1.trans h10, h00, h01⟩)⟩
    · exact ⟨R₁, R₀, hR₁i (hGi _), hR₀i (hGi _), hR₁r ▸ hR₀r ▸ hd.symm,
        hR₁r ▸ hR₀r ▸ (union_comm _ _).trans hU,
        hR₁0.trans h11, .inr (.inl ⟨hR₁1.trans h10, hR₀0.trans h01, hR₀1.trans h00⟩)⟩
  · -- a torus for each rim
    have hone : ∀ b, ∃ A : C(Circle × I, X), Injective A ∧ range A = T b ∩ cut c' ∧
        circleAt A 0 = corner c' (endOf b) 1 ∧ circleAt A 1 = corner c' (endOf b) (-1) :=
      fun b => by
      obtain ⟨e⟩ := htori (endOf b) (by cases b <;> simp [endOf])
      obtain ⟨next, ε, G, hε, hGi, -, hGU, hG0, hG1, -⟩ := exists_torusAnnuli hc e (ι := Unit)
        (fun _ => b) (fun _ _ _ => rfl) (fun b' => by
          refine ⟨fun h => ⟨(), by_contra fun hne => hT ?_⟩,
            fun ⟨_, h⟩ => h ▸ mem_connectedComponentIn (hb0 b)⟩
          have h' : T b = T b' := connectedComponentIn_eq h
          cases b <;> cases b' <;> first | exact absurd rfl hne | exact h' | exact h'.symm) hn'
      have hU : range (G ()) = T b ∩ cut c' := by
        rw [← hGU]
        exact (iUnion_eq_const fun _ => rfl).symm
      rcases hε () with h | h
      · refine ⟨G (), hGi _, hU, ?_, ?_⟩
        · exact (hG0 ()).trans (by rw [h])
        · exact (hG1 ()).trans (by rw [Subsingleton.elim (next ()) (), h])
      · obtain ⟨R, hRr, -, hR0, hR1, hRi⟩ := exists_reverse (G ())
        refine ⟨R, hRi (hGi _), hRr.trans hU, hR0.trans ?_, hR1.trans ?_⟩
        · exact (hG1 ()).trans (by rw [Subsingleton.elim (next ()) (), h, neg_neg])
        · exact (hG0 ()).trans (by rw [h])
    obtain ⟨G, hGi, hGr, hG0, hG1⟩ := hone false
    obtain ⟨H, hHi, hHr, hH0, hH1⟩ := hone true
    refine ⟨G, H, hGi, hHi, ?_, by rw [hrims, union_inter_distrib_right, hGr, hHr], hG0,
      .inl ⟨hG1, hH0, hH1⟩⟩
    rw [hGr, hHr]
    refine (disjoint_left.2 fun y hy hy' => hT ?_).mono inter_subset_left inter_subset_left
    exact (connectedComponentIn_eq hy).trans (connectedComponentIn_eq hy').symm

end NormalSurfaces.AnnulusCut
