import Canon.Other.Proofs.Lemmas.Manifold.Torsion.MiddleRibbons

/-!
# The real constants of the flags into the subcomplex

Let ribbons about a subcomplex of dimension one, completed off the middle band, sweep the values
on the segments between incident middle flags, each ribbon used detected by an integer weight on
the middle faces, and let at every component some dual cycle be twisted wherever no parameter has
exponential one. Then the flags that start in the subcomplex, twisted by these values, have one
real constant per component as torsion, up to sign and gauge.

## Main results

* `Canon.IsDualCycle.subset_component_iff`
* `Canon.SmoothTriangulation.IsFlagSubdivision.exists_middle_constants`
-/

noncomputable section

open Set Topology
open scoped Manifold
open Canon.BasedChainComplex (IsSquareZero twist ofFaces)

namespace Canon

variable {V : Type} [Fintype V] [LinearOrder V] {K : Set (Finset V)} {C C₀ : Finset V}
  {o : Finset V → ℤ} {k : ℕ} {τ : ℕ → Finset V}

omit [Fintype V] in
/-- The tetrahedra of a dual cycle meet the same component of the core. -/
theorem IsDualCycle.subset_component_iff (hτ : IsDualCycle K C k τ) (h : IsCoreComplex K C o)
    (hclosed : ∀ s ∈ K, s ⊆ C → (s ∩ C₀).Nonempty → s ⊆ C₀) (i j : ℕ) :
    τ i ∩ C ⊆ C₀ ↔ τ j ∩ C ⊆ C₀ := by
  have hface : ∀ i, τ i ∩ C ∈ K := fun i => h.mem_of_subset _ (hτ.tet i).1.mem _
    Finset.inter_subset_left (hτ.tet i).1.inter_nonempty
  have hstep : ∀ i, τ i ∩ C ⊆ C₀ ↔ τ (i + 1) ∩ C ⊆ C₀ := fun i => by
    obtain ⟨x, hx⟩ := (hτ.wall i).1.inter_nonempty
    rw [Finset.mem_inter, Finset.mem_inter] at hx
    exact ⟨fun h' => hclosed _ (hface _) Finset.inter_subset_right
        ⟨x, by simp [hx.1.2, hx.2, h' (Finset.mem_inter.2 ⟨hx.1.1, hx.2⟩)]⟩,
      fun h' => hclosed _ (hface _) Finset.inter_subset_right
        ⟨x, by simp [hx.1.1, hx.2, h' (Finset.mem_inter.2 ⟨hx.1.2, hx.2⟩)]⟩⟩
  have key : ∀ i, τ i ∩ C ⊆ C₀ ↔ τ 0 ∩ C ⊆ C₀ := fun i => by
    induction i with
    | zero => rfl
    | succ i ih => exact (hstep i).symm.trans ih
  exact (key i).trans (key j).symm

namespace SmoothTriangulation

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) 1 M] [Nonempty M]
  {T T' : SmoothTriangulation 3 M} {F : Fin T'.numVertices → Finset (Fin T.numVertices)}
  {C : Finset (Fin T.numVertices)}

open Classical in
/-- **The constants of the middle flags.** The flags from the subcomplex, twisted by values that
are on incident ones the sweeps of ribbons completed off the middle band, have per component one
real torsion up to sign and gauge. -/
theorem IsFlagSubdivision.exists_middle_constants (h : T.IsFlagSubdivision T' F)
    {oK : Finset (Fin T.numVertices) → ℤ} (hK : IsCoreComplex T.complex.faces C oK)
    {o : {s // s ∈ T.complex.faces} → ℤ}
    (hE : IsExactAbove (fun r s : {s // s ∈ T.complex.faces} => r.1 ⊂ s.1)
      (fun s => s.1.card - 1) 3 (fun r s => simplexIncidence r.1 s.1) o)
    (hunit : ∀ r s : {s // s ∈ T.complex.faces}, r.1 ⊆ s.1 → s.1.card - 1 = r.1.card - 1 + 1 →
      simplexIncidence r.1 s.1 * simplexIncidence r.1 s.1 = 1)
    {κ₀ : Type*} [DecidableEq κ₀] {C₁ : κ₀ → Finset (Fin T.numVertices)} (hC₁ : ∀ j, C₁ j ⊆ C)
    (hclosed : ∀ j, ∀ s ∈ T.complex.faces, s ⊆ C → (s ∩ C₁ j).Nonempty → s ⊆ C₁ j)
    (hcover : ∀ v ∈ C, ∃ j, v ∈ C₁ j) (hdisj : ∀ i j v, v ∈ C₁ i → v ∈ C₁ j → i = j)
    (htwo : ∀ j (v : {s // s ∈ T.complex.faces}), v.1.card = 1 → v.1 ⊆ C₁ j →
      (Finset.univ.filter fun e : {s // s ∈ T.complex.faces} => v.1 ⊂ e.1 ∧ e.1 ⊆ C).card = 2)
    (hconn : ∀ j (v v' : {s // s ∈ T.complex.faces}), v.1.card = 1 → v.1 ⊆ C₁ j →
      v'.1.card = 1 → v'.1 ⊆ C₁ j → Relation.ReflTransGen
        (fun a b : {s // s ∈ T.complex.faces} =>
          ∃ e : {s // s ∈ T.complex.faces}, e.1 ⊆ C ∧ a.1 ⊂ e.1 ∧ b.1 ⊂ e.1) v v')
    {δ : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) (1 / 3)) {κ : Type} [Fintype κ] (R : κ → RibbonCycle F C δ)
    {k : κ → ℕ} {τ : κ → ℕ → Finset (Fin T.numVertices)}
    (hR : ∀ l, IsDualCycle T.complex.faces C (k l) (τ l) ∧
      (R l).side = Finset.univ.filter fun v => F v ∈ dualCycleSide (k l) (τ l))
    {b t : κ → ℕ → {s // s ∈ T.complex.faces}} (hb : ∀ l i, (b l i).1 = τ l i ∩ τ l (i + 1))
    (ht : ∀ l i, (t l i).1 = τ l i)
    {Z : Set (EuclideanSpace ℝ (Fin 3))} {rd : C(↥Z, M)} (hrd : IsEmbedding rd)
        (hrange : (T'.offWeight (Finset.univ.filter fun v => ¬F v ⊆ C) ⁻¹' Icc (1 / 4 : ℝ)
          (3 / 4)) ⊆ range rd)
    {Rb : κ → singularChains (EuclideanSpace ℝ (Fin 3)) 2}
    (hRb : ∀ l, Rb l ∈ chainsWithin
      (Subtype.val '' (rd ⁻¹' image2 (R l).loop (Icc 0 1) (Icc 0 1))) 2)
    (hRbV : ∀ l, singularBoundary (EuclideanSpace ℝ (Fin 3)) 1 (Rb l) ∈
      chainsWithin (Subtype.val '' (rd ⁻¹' (T'.offWeight (Finset.univ.filter fun v => ¬F v ⊆ C) ⁻¹'
          Icc (1 / 4 : ℝ) (3 / 4))))ᶜ 1)
    {N : ℕ} {S₀ : Fin N → singularChains (EuclideanSpace ℝ (Fin 3)) 2}
    (hS₀ : ∀ i, S₀ i ∈ chainsWithin (Subtype.val ''
        (rd ⁻¹' (T'.offWeight (Finset.univ.filter fun v => ¬F v ⊆ C) ⁻¹' Icc (1 / 4 : ℝ) (3 / 4))))ᶜ
          2) (n : κ → Fin N → ℤ)
    {P : κ → Prop} (hn : ∀ l, ¬P l → n l = 0)
    (hdet : ∀ l, P l → ∃ ω : {s // s ∈ T.complex.faces} → {s // s ∈ T.complex.faces} → ℤ,
      (∀ x y z, ¬x.1 ⊆ C → (x.1 ∩ C).Nonempty → x.1 ⊆ y.1 → y.1 ⊆ z.1 →
        ω x z = ω x y + ω y z) ∧
      EndingFlag.windingSum ω (k l) (b l) (t l) ≠ 0)
    (G : (EndingFlag (fun r s : {s // s ∈ T.complex.faces} => r.1 ⊂ s.1) (fun s => ¬s.1 ⊆ C) 3) →
        (EndingFlag (fun r s : {s // s ∈ T.complex.faces} => r.1 ⊂ s.1) (fun s => ¬s.1 ⊆ C) 3)
          → Fin N → ℤ)
    (hG : ∀ r s, r.first.1 ⊆ C → EndingFlag.incidence r s ≠ 0 → ∀ γ : SingularSimplex ↥Z 1,
      (∀ x, rd (γ x) = T'.extend (x.1 0 • simplexBarycentre (EndingFlag.simplexOf F r) +
        x.1 1 • simplexBarycentre (EndingFlag.simplexOf F s))) →
      ∀ i, G r s i = FieldDegree.sweepDegree (∑ l, n l i • Rb l + S₀ i)
        (SingularSimplex.toChain ((subtypeInclusion Z).comp γ)))
    (hnontriv : ∀ j (u : Fin N → ℂ), (∀ i, Complex.exp (2 * u i) ≠ 1) →
      ∃ q, τ q 0 ∩ C ⊆ C₁ j ∧ ∀ g, EndingFlag.IsStepValue
        (face := fun s : {s // s ∈ T.complex.faces} => s.1) (C₁ j) G g →
          exponentChar u (EndingFlag.windingSum g (k q) (b q) (t q)) ≠ 1) :
    ∃ comp : {s : (EndingFlag (fun r s : {s // s ∈ T.complex.faces} => r.1 ⊂ s.1)
        (fun s => ¬s.1 ⊆ C) 3) // ¬¬s.first.1 ⊆ C} → κ₀,
      (∀ r s, EndingFlag.incidence r.1 s.1 ≠ 0 → comp r = comp s) ∧
      ∃ K : κ₀ → ℝ, ∀ u : Fin N → ℂ, (∀ i, Complex.exp (2 * u i) ≠ 1) →
        ∀ j (c : {s // comp s = j} → ℂˣ) (a : _ → _ → ℂ)
          (ha : IsSquareZero (fun s : {s // comp s = j} => s.1.1.deg) a),
        (∀ r s, s.1.1.deg = r.1.1.deg + 1 → a r s * c s =
          c r * twist (fun r s : {s // comp s = j} => EndingFlag.incidence r.1.1 s.1.1)
            (fun r s => exponentChar u (G r.1.1 s.1.1)) r s) →
        ∃ (h : (ofFaces _ a ha).IsAcyclic) (ε : ℤˣ), h.torsion =
          ((ε : ℤ) : ℂ) * (∏ s, (c s : ℂ) ^ ((-1 : ℤ) ^ (s.1.1.deg + 1))) * (K j : ℂ) := by
  -- the components of the first faces
  have hne : ∀ s : {s // s ∈ T.complex.faces}, s.1.Nonempty := fun s =>
    (T.complex.isRelLowerSet_faces s.2).1
  have hsub : ∀ (s : {s // s ∈ T.complex.faces}) j x, s.1 ⊆ C → x ∈ s.1 → x ∈ C₁ j →
      s.1 ⊆ C₁ j := fun s j x hs hx hxj => hclosed j _ s.2 hs ⟨x, Finset.mem_inter.2 ⟨hx, hxj⟩⟩
  have hex : ∀ s : {s : (EndingFlag (fun r s : {s // s ∈ T.complex.faces} => r.1 ⊂ s.1)
      (fun s => ¬s.1 ⊆ C) 3) // ¬¬s.first.1 ⊆ C}, ∃ j, s.1.first.1 ⊆ C₁ j := fun s => by
    obtain ⟨x, hx⟩ := hne s.1.first
    obtain ⟨j, hj⟩ := hcover x (not_not.1 s.2 hx)
    exact ⟨j, hsub _ j x (not_not.1 s.2) hx hj⟩
  choose comp hcomp using hex
  have huniq : ∀ {s j}, s.1.first.1 ⊆ C₁ j → comp s = j := fun {s j} hj => by
    obtain ⟨x, hx⟩ := hne s.1.first
    exact hdisj _ _ x (hcomp s hx) (hj hx)
  refine ⟨comp, fun r s hrs => (huniq ((EndingFlag.first_subset_of_incidence
    (face := fun s : {s // s ∈ T.complex.faces} => s.1) hrs).trans (hcomp r))).symm, ?_⟩
  refine EndingFlag.exists_constants_of_components
    (face := fun s : {s // s ∈ T.complex.faces} => s.1) comp
    (fun s j => ⟨fun e => e ▸ hcomp s, huniq⟩) hC₁
    (fun u : Fin N → ℂ => ∀ i, Complex.exp (2 * u i) ≠ 1)
    (fun u r s => exponentChar u (G r s)) fun j => ?_
  obtain ⟨χ, hadd, hoff, hGχ⟩ := h.exists_middle_crossings hδ R hR hrd hrange hRb hRbV hS₀ n G hG
    hb ht
  let κj := {l // P l ∧ τ l 0 ∩ C ⊆ C₁ j}
  have hcard : ∀ s : {s // s ∈ T.complex.faces}, s.1.card = s.1.card - 1 + 1 := fun s => by
    have := (hne s).card_pos
    omega
  have hdown : ∀ (s : {s // s ∈ T.complex.faces}) A, A ⊆ s.1 → A.Nonempty →
      ∃ t : {s // s ∈ T.complex.faces}, t.1 = A := fun s A hA hA' =>
    ⟨⟨A, (T.complex.isRelLowerSet_faces s.2).2 hA hA'⟩, rfl⟩
  have hcore : ∀ r : {s // s ∈ T.complex.faces}, r.1 ⊆ C → r.1.card - 1 ≤ 1 := fun r hr => by
    have := hK.card_core_le _ r.2 hr
    omega
  have hC₀ : C₁ j ⊆ C := hC₁ j
  have hcl : ∀ r : {s // s ∈ T.complex.faces}, r.1 ⊆ C → (r.1 ∩ C₁ j).Nonempty → r.1 ⊆ C₁ j :=
    fun r hr h' => hclosed j _ r.2 hr h'
  have hcyc : ∀ l, EndingFlag.IsFaceCycle (fun s : {s // s ∈ T.complex.faces} => s.1)
      (fun s => s.1.card - 1) C (k l) (b l) (t l) := fun l =>
    { two_le := by linarith [(hR l).1.three_le]
      periodic_wall := fun i => Subtype.ext <| by
        rw [hb, hb, add_right_comm, (hR l).1.periodic, (hR l).1.periodic]
      periodic_tet := fun i => Subtype.ext <| by rw [ht, ht, (hR l).1.periodic]
      dim_wall := fun i => by
        show (b l i).1.card - 1 = 2
        rw [hb, ((hR l).1.wall i).2]
      dim_tet := fun i => by
        show (t l i).1.card - 1 = 3
        rw [ht, ((hR l).1.tet i).2]
      wall_meets := fun i => by
        show ((b l i).1 ∩ C).Nonempty
        rw [hb]
        exact ((hR l).1.wall i).1.inter_nonempty
      wall_left := fun i => by
        show (b l i).1 ⊂ (t l i).1
        rw [hb, ht]
        refine Finset.inter_subset_left.ssubset_of_ne fun e => ?_
        have := ((hR l).1.wall i).2
        rw [e, ((hR l).1.tet i).2] at this
        omega
      wall_right := fun i => by
        show (b l i).1 ⊂ (t l (i + 1)).1
        rw [hb, ht]
        refine Finset.inter_subset_right.ssubset_of_ne fun e => ?_
        have := ((hR l).1.wall i).2
        rw [e, ((hR l).1.tet (i + 1)).2] at this
        omega
      injOn_wall := fun i hi i' hi' e => (hR l).1.injOn hi hi'
        ((hR l).1.wall_inj hK (by rw [← hb, ← hb, e]))
      injOn_tet := fun i hi i' hi' e => (hR l).1.injOn hi hi' (by rw [← ht, ← ht, e]) }
  have hside : ∀ (l : κ), τ l 0 ∩ C ⊆ C₁ j → ∀ i, (b l i).1 ∩ C ⊆ C₁ j := fun l hl i => by
    refine (Finset.inter_subset_inter_right ?_).trans
      (((hR l).1.subset_component_iff hK (hclosed j) i 0).2 hl)
    rw [hb]
    exact Finset.inter_subset_left
  have hfar : ∀ (l : κ), ¬τ l 0 ∩ C ⊆ C₁ j → ∀ s : (EndingFlag
      (fun r s : {s // s ∈ T.complex.faces} => r.1 ⊂ s.1) (fun s => ¬s.1 ⊆ C) 3), s.first.1 ⊆ C₁ j →
      ¬EndingFlag.IsSideFlag (face := fun s : {s // s ∈ T.complex.faces} => s.1)
        (b l) (t l) s := fun l hl s hs hside' => by
    have hlast := hside'.2 (Fin.last _) (by rw [s.seq_last]; exact s.mem_last)
    rw [s.seq_last] at hlast
    obtain ⟨i, hi⟩ : ∃ i, s.last.1 ⊆ τ l i := by
      rcases hlast with ⟨i, e⟩ | ⟨i, e⟩
      · exact ⟨i, by rw [e, hb]; exact Finset.inter_subset_left⟩
      · exact ⟨i, by rw [e, ht]⟩
    refine hl (((hR l).1.subset_component_iff hK (hclosed j) i 0).1 ?_)
    obtain ⟨x, hx⟩ := hne s.first
    have hxl : x ∈ s.last.1 := by
      have := EndingFlag.first_subset_seq (face := fun s : {s // s ∈ T.complex.faces} => s.1) s
        rfl (Fin.last _) hx
      rwa [s.seq_last] at this
    exact hclosed j _ (hK.mem_of_subset _ ((hR l).1.tet i).1.mem _ Finset.inter_subset_left
      ((hR l).1.tet i).1.inter_nonempty) Finset.inter_subset_right
      ⟨x, Finset.mem_inter.2 ⟨Finset.mem_inter.2 ⟨hi hxl, hC₀ (hs hx)⟩, hs hx⟩⟩
  have hχ : ∀ l, EndingFlag.IsCrossing (face := fun s : {s // s ∈ T.complex.faces} => s.1)
      (C₁ j) (χ l) := fun l => ⟨fun r u u' s hr => hadd l r u u' s (hr.trans hC₀),
    fun r s hr hrs hrest => hoff l r s (hr.trans hC₀) hrs
      ⟨fun h' => ⟨(EndingFlag.first_subset_of_incidence
          (face := fun s : {s // s ∈ T.complex.faces} => s.1) hrs).trans h'.1,
        (EndingFlag.restFaces_iff (face := fun s : {s // s ∈ T.complex.faces} => s.1) hrest).1
          h'.2⟩,
      fun h' => ⟨hr.trans hC₀,
        (EndingFlag.restFaces_iff (face := fun s : {s // s ∈ T.complex.faces} => s.1) hrest).2
          h'.2⟩⟩⟩
  choose g hg using fun l : κj => EndingFlag.IsCrossing.exists_stepValue
    (face := fun s : {s // s ∈ T.complex.faces} => s.1) Subtype.val_injective hne hdown hC₀ hcl
    (hχ l.1)
  obtain ⟨ψ, g₀, hψ, hg₀, ha⟩ := EndingFlag.exists_crossing_windingSum_ne_zero (C := C) (C₀ := C₁ j)
    (face := fun s : {s // s ∈ T.complex.faces} => s.1) Subtype.val_injective hne hC₀
    (fun l : κj => k l.1) (fun l => b l.1) (fun l => t l.1) fun l => hdet l.1 l.2.1
  have hW : ∀ r s : (EndingFlag (fun r s : {s // s ∈ T.complex.faces} => r.1 ⊂ s.1)
      (fun s => ¬s.1 ⊆ C) 3), r.first.1 ⊆ C₁ j → EndingFlag.incidence r s ≠ 0 →
      G r s = ∑ l : κj, χ l.1 r s • n l.1 := fun r s hr hrs => by
    rw [hGχ r s (hr.trans hC₀) hrs, ← Finset.sum_subtype
      (Finset.univ.filter fun l => P l ∧ τ l 0 ∩ C ⊆ C₁ j) (fun l => by simp)
      (fun l => χ l r s • n l)]
    refine (Finset.sum_subset (Finset.filter_subset _ _) fun l _ hl => ?_).symm
    by_cases hP : P l
    · have hl' : ¬τ l 0 ∩ C ⊆ C₁ j := fun h' => hl (by simp [hP, h'])
      rw [hoff l r s (hr.trans hC₀) hrs (iff_of_false (hfar l hl' r hr) (hfar l hl' s
        ((EndingFlag.first_subset_of_incidence
          (face := fun s : {s // s ∈ T.complex.faces} => s.1) hrs).trans hr))), zero_smul]
    · rw [hn l hP, smul_zero]
  refine EndingFlag.exists_real_torsion_middle hE Subtype.val_injective hcard hdown hcore hC₀ hcl
    (fun r s hrs hd h0 => by simpa [h0] using hunit r s hrs hd)
    (fun v hv hvj => htwo j v (by have := hcard v; omega) hvj)
    (fun l : κj => hcyc l.1) (fun l => hside l.1 l.2.2)
    (fun l => (hχ l.1).add) (fun l r s hr => hoff l.1 r s (hr.trans hC₀)) hψ hg hg₀ ha
    (fun v v' e hv hv' hvv he hve hv'e => ?_)
    (fun v v' hv hvj hv' hv'j => hconn j v v' (by have := hcard v; omega) hvj
      (by have := hcard v'; omega) hv'j)
    (fun l : κj => n l.1) (fun u hu => ?_) G hW
  · have hc : ∀ s : {s // s ∈ T.complex.faces}, s.1.card - 1 = 0 → ∃ a, s.1 = {a} := fun s hs =>
      Finset.card_eq_one.1 (by have := hcard s; omega)
    obtain ⟨a, ha'⟩ := hc v hv
    obtain ⟨a', ha''⟩ := hc v' hv'
    have hne' : a ≠ a' := fun e' => hvv (Subtype.ext (by rw [ha', ha'', e']))
    have he' : e.1 = {a, a'} := by
      refine (Finset.eq_of_subset_of_card_le (Finset.insert_subset
        (hve.subset (ha' ▸ Finset.mem_singleton_self a))
        (Finset.singleton_subset_iff.2 (hv'e.subset (ha'' ▸ Finset.mem_singleton_self a'))))
        ?_).symm
      rw [Finset.card_pair hne', hcard e, he]
    show simplexIncidence v.1 e.1 + simplexIncidence v'.1 e.1 = 0
    rw [ha', ha'', he']
    exact simplexIncidence_singleton_add hne'
  · obtain ⟨q, hq, hne₁⟩ := hnontriv j u hu
    refine ⟨k q, b q, t q, hcyc q, hside q hq, ?_⟩
    have hstep : EndingFlag.IsStepValue (face := fun s : {s // s ∈ T.complex.faces} => s.1)
        (C₁ j) G fun x y => ∑ l : κj, g l x y • n l.1 :=
      fun s r r' hs hsC hsb hrs hr's hrl h₁ h₂ => by
      have hr : r'.first.1 ⊆ C₁ j := h₁ ▸ hsC
      have hr0 : r.first.1 ⊆ C₁ j := by
        have hr1 : r.deg = 1 := by have := EndingFlag.deg_of_incidence hrs; omega
        obtain ⟨i, hi⟩ := EndingFlag.exists_of_incidence hr1 hs hrs
        have h₀ := congrFun hi 0
        have h₁' := congrFun hi (Fin.last 1)
        rw [r.seq_zero] at h₀
        rw [r.seq_last, hrl] at h₁'
        fin_cases i
        · exact absurd h₁' fun e' => (s.isFlagFor_seq hs 1).ne (congrArg Subtype.val e')
        · rw [h₀]; show (s.seq hs 0).1 ⊆ C₁ j; rw [s.seq_zero]; exact hsC
        · rw [h₀]; show (s.seq hs 0).1 ⊆ C₁ j; rw [s.seq_zero]; exact hsC
      rw [hW _ _ hr hr's, hW _ _ hr0 hrs, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun l _ => by
        rw [← sub_smul, hg l s r r' hs hsC hsb hrs hr's hrl h₁ h₂]
    have := hne₁ _ hstep
    convert this using 3
    simp only [EndingFlag.windingSum, Finset.sum_smul, sub_smul, ← Finset.sum_sub_distrib]
    rw [Finset.sum_comm]

end SmoothTriangulation

end Canon

end
