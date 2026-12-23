/-
Local functions of piecewise-linear graphs have limits at topological ones.
-/
import Canon.Lemmas.BordismPresentation.StringNet.Closed.LoopUniqueClass
import Canon.Lemmas.Links5.Proofs.StringNet.FrameExists
import Canon.Lemmas.Links5.Proofs.StringNet.Hybrid

/-!
# Limits of local functions of piecewise-linear graphs

Two piecewise-linear graphs near a topological one are joined by hybrids, each of which differs from
the next in a small disc around one centre only. So a function that does not notice such changes,
such as the class in a string-net space, has one value at all of them.

## Main definitions

* `Links5.StringNet.IsLocal`: functions that depend on the values in discs only.

## Main results

* `Links5.StringNet.IsLocal.exists_isLimit`: local functions have limits.
-/

open CategoryTheory MonoidalCategory Set Filter Topology Function
open scoped Manifold

namespace Links5.StringNet

open BordismPresentation.StringNet (SurfaceOrientation IsEmbeddedDisc GraphData ColouredGraph
  HasValue Leg legsObj netClass unitSquare openUnitSquare)
open BordismPresentation.StringNets

universe w s v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S] [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))]
  {σ : SurfaceOrientation S} {U : Set S} {D : GraphData C S}
  {p q : (Fin D.numVertices → S) × (Fin D.numEdges → ℝ → S)} {H H' : ColouredGraph C σ U} {N : ℕ}

/-- A window of an edge of a graph is injective. -/
theorem injOn_window (hN : 2 ≤ N) (hH : H.toGraphData = placed D p) (e : Fin D.numEdges) {i : ℕ}
    (hi : i < N) : InjOn (p.2 e) (Icc ((i : ℝ) / N) ((i + 1) / N)) := by
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  have hi' : (i : ℝ) + 1 ≤ N := by exact_mod_cast hi
  have hI : Icc ((i : ℝ) / N) ((i + 1) / N) ⊆ Icc 0 1 :=
    Icc_subset_Icc (by positivity) ((div_le_one hN').2 hi')
  intro t ht t' ht' h
  by_cases h1 : t ∈ Ioo (0 : ℝ) 1
  · exact (eq_of_placed hH h1 (hI ht') h).2.symm
  by_cases h2 : t' ∈ Ioo (0 : ℝ) 1
  · exact (eq_of_placed hH h2 (hI ht) h.symm).2
  -- both times are ends of the edge, and the window is short
  have key : ∀ r ∈ Icc ((i : ℝ) / N) ((i + 1) / N), r ∉ Ioo (0 : ℝ) 1 → r = 0 ∨ r = 1 :=
    fun r hr hr' => (hI hr).1.eq_or_lt.imp Eq.symm fun h0 =>
      (hI hr).2.eq_or_lt.resolve_right fun h1 => hr' ⟨h0, h1⟩
  have hlen : ((i : ℝ) + 1) / N - i / N < 1 := by
    rw [← sub_div, add_sub_cancel_left, div_lt_one hN']
    exact_mod_cast hN
  rcases key t ht h1 with rfl | rfl <;> rcases key t' ht' h2 with rfl | rfl
  · rfl
  · linarith [ht.1, ht'.2]
  · linarith [ht'.1, ht.2]
  · rfl

variable {k : Type w} [Field k] [Preadditive C] [Linear k C] [PivotalCategoryB C] {X : Type*}
  [AddCommGroup X] [Module k X] {W F : Set S} {f : ColouredGraph C σ U → X}

variable (k) in
/-- The function `f` of piecewise-linear graphs is local in the set `W`: it has the same value at
graphs that are equal up to their numbering and their parameters, and its values at the graphs of a
null combination in a disc in `W`, with the coefficients, add up to zero. -/
structure IsLocal (W : Set S) (f : ColouredGraph C σ U → X) : Prop where
  /-- Graphs that are equal up to their numbering and their parameters. -/
  congr : ∀ {G G' : ColouredGraph C σ U}, G.AgreeOutside G'.toGraphData ∅ → f G = f G'
  /-- Graphs that agree outside a disc and have values in it that add up to zero. -/
  null : ∀ {n : ℕ} {x : Fin n → k} {G : Fin n → ColouredGraph C σ U} {h : ℂ → S}
    {L : List (Leg C)} {y : Fin n → (𝟙_ C ⟶ legsObj L)}, IsEmbeddedDisc σ W h →
    (∀ i, HasValue (G i).toGraphData h unitSquare L (y i)) →
    (∀ i j, (G i).AgreeOutside (G j).toGraphData (h '' unitSquare)) → ∑ i, x i • y i = 0 →
    ∑ i, x i • f (G i) = 0

/-- A local function has the same value at graphs with the same value in a disc that agree
outside. -/
theorem IsLocal.eq_of_hasValue (hf : IsLocal k W f) {G G' : ColouredGraph C σ U} {h : ℂ → S}
    {L : List (Leg C)} {y : 𝟙_ C ⟶ legsObj L} (hd : IsEmbeddedDisc σ W h)
    (hv : HasValue G.toGraphData h unitSquare L y) (hv' : HasValue G'.toGraphData h unitSquare L y)
    (ha : G.AgreeOutside G'.toGraphData (h '' unitSquare)) : f G = f G' := by
  have := hf.null (x := ![1, -1]) (G := ![G, G']) (y := ![y, y]) hd
    (Fin.forall_fin_two.2 ⟨hv, hv'⟩) (Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2
      ⟨agreeOutside_self _ _, ha⟩, Fin.forall_fin_two.2 ⟨⟨ha.2, ha.1⟩, agreeOutside_self _ _⟩⟩)
    (by simp [Fin.sum_univ_two])
  rw [← sub_eq_zero]
  simpa [Fin.sum_univ_two, sub_eq_add_neg] using this

variable (k) in
/-- The class in the string-net space is local. -/
theorem isLocal_netClass :
    IsLocal k U fun G : ColouredGraph C σ U => netClass k σ (Finsupp.single G 1) where
  congr := netClass_eq_of_agreeOutside_empty
  null {n x G h L y} hd hv ha h0 := by
    have : netClass k σ (∑ i, Finsupp.single (G i) (x i)) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).2
        (Submodule.subset_span ⟨n, x, G, L, h, y, hd, hv, ha, h0, rfl⟩)
    rw [← this, map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [← map_smul, Finsupp.smul_single', mul_one]

/-- A local function has the same value at graphs with the same positions for all times in
`[0, 1]`. -/
theorem IsLocal.eq_of_eqOn (hf : IsLocal k W f) (hH : H.toGraphData = placed D p)
    (hH' : H'.toGraphData = placed D q) (hv : ∀ v, p.1 v = q.1 v)
    (he : ∀ e, EqOn (p.2 e) (q.2 e) (Icc 0 1)) : f H = f H' := by
  refine hf.congr ?_
  rw [GraphData.AgreeOutside, hH, hH']
  exact ⟨occursOutside_of_change D (vx := p.1) (ed := p.2) (fun v => .inl (hv v).symm)
      (fun e t ht => .inl (he e ht).symm) fun _ _ _ _ => Eventually.of_forall fun _ h => h,
    occursOutside_of_change D (vx := q.1) (ed := q.2) (fun v => .inl (hv v))
      (fun e t ht => .inl (he e ht)) fun _ _ _ _ => Eventually.of_forall fun _ h => h⟩

variable [T2Space S] {V : Fin D.numVertices → Set S} {A : Fin D.numEdges → ℕ → Bool → Set S}
  {B : Fin D.numEdges → ℕ → Set S} {c : Fin D.numVertices ⊕ Fin D.numEdges × ℕ} {g : ℂ → S}

/-- **A change at one centre** does not change a local function. -/
theorem IsLocal.eq_of_isFrameDisc (hC : IsUnitCentral C) (hf : IsLocal k W f)
    (hN : 0 < N) (hg : IsFrameDisc σ W D N V A B c g)
    (hH : H.toGraphData = placed D p) (hH' : H'.toGraphData = placed D q)
    (hp : ∀ v, p.1 v ∈ V v) (hq : ∀ v, q.1 v ∈ V v)
    (hpw : ∀ e, ∀ i < N, MapsTo (p.2 e) (Icc (i / N) ((i + 1) / N)) (frameWindow A B e i))
    (hqw : ∀ e, ∀ i < N, MapsTo (q.2 e) (Icc (i / N) ((i + 1) / N)) (frameWindow A B e i))
    (hv : ∀ v, .inl v ≠ c → p.1 v = q.1 v)
    (he : ∀ e, ∀ i < N, centre D N e i ≠ c → centre D N e (i + 1) ≠ c →
      EqOn (p.2 e) (q.2 e) (Icc (i / N) ((i + 1) / N))) : f H = f H' := by
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hsub : centredBox squareCentre (3 * (1 / 8)) ⊆ openUnitSquare := by
    rintro z ⟨⟨h1, h2⟩, h3, h4⟩
    simp only at h1 h2 h3 h4
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  obtain ⟨R, -, hRsub, hR, hRd, L, y, hvalue⟩ :=
    exists_valueBox hg.isEmbeddedDisc H (m := squareCentre) (s := 1 / 8) (by norm_num) hsub
  have hbox : g '' interior (centredBox squareCentre (1 / 8)) ⊆ (g ∘ R) '' openUnitSquare := by
    rw [image_comp]
    exact image_mono (interior_subset.trans hR)
  have hRg : (g ∘ R) '' unitSquare ⊆ g '' unitSquare := by
    rw [image_comp]
    exact image_mono (hRsub.trans (hsub.trans openUnitSquare_subset))
  obtain ⟨D', l₁, l₂, l₃, l₄, l₅, l₆, l₇, l₈, l₉, l₁₀, l₁₁⟩ := H
  dsimp only at hH
  subst hH
  have key := hasValue_and_agreeOutside_of_change hC hRd _ H' (vx := q.1) (ed := q.2) hH'
    (fun v => ?_) (fun e t ht => ?_) (fun v w hv hw => ?_) (fun e hsub' => ?_) hvalue
  · exact hf.eq_of_hasValue hRd hvalue key.1 key.2
  · by_cases h : .inl v = c
    · exact .inr ⟨hbox (hg.vertex v h.symm (hq v)), hbox (hg.vertex v h.symm (hp v))⟩
    · exact .inl (hv v h).symm
  · obtain ⟨i, hi, hti⟩ := exists_window hN ht
    have key : ∀ s : Bool, centre D N e (i + s.toNat) = c →
        EqOrBothMem ((g ∘ R) '' openUnitSquare) (q.2 e t) (p.2 e t) := fun s hs =>
      .inr ⟨hbox (hg.window e i hi s hs (hqw e i hi hti)),
        hbox (hg.window e i hi s hs (hpw e i hi hti))⟩
    by_cases h : centre D N e i = c
    · exact key false h
    by_cases h' : centre D N e (i + 1) = c
    · exact key true h'
    · exact .inl (he e i hi h h' hti).symm
  · exact hg.eq_of_vertex v w ⟨_, hp v, hRg hv⟩ ⟨_, hp w, hRg hw⟩
  · obtain ⟨i, hi, hdis⟩ := hg.exists_disjoint e
    have hti : (i : ℝ) / N ∈ Icc ((i : ℝ) / N) ((i + 1) / N) := ⟨le_rfl, by gcongr; linarith⟩
    have htI : (i : ℝ) / N ∈ Icc (0 : ℝ) 1 := ⟨by positivity,
      (div_le_one hN').2 (by exact_mod_cast hi.le)⟩
    exact disjoint_left.1 hdis (hpw e i hi hti) (hRg (hsub' ⟨_, htI, rfl⟩))

/-- **Local functions have limits**: all piecewise-linear graphs near a topological one, which
coincide with it where the function is not known to be local, have one value. -/
theorem IsLocal.exists_isLimit (hC : IsUnitCentral C)
    (hf : IsLocal k W f) (hU : IsOpen U) (hW : IsOpen W) (hF : U ⊆ W ∪ interior F)
    {G : Canon.StringNet.ColouredGraph (topOrientation σ) U
      (∅ : Canon.StringNet.BoundaryValue S C)} (hD : G.toGraphData = topData D) :
    ∃ c, IsLimit F f D c := by
  classical
  obtain ⟨N, V, A, B, hN, hFr, -, hBU, hdv, hde, T, hT, hTp⟩ := exists_frame hU hD
    (W₀ := fun j : Bool => cond j W (interior F)) (by rintro (_ | _); exacts [isOpen_interior, hW])
    fun x hx => mem_iUnion.2 ((hF hx).elim (⟨true, ·⟩) (⟨false, ·⟩))
  have hN0 : 0 < N := by omega
  replace hT := nearby_le F _ hT
  by_cases hex : ∃ p ∈ T, SameIn F (D.vertex, D.edge) p ∧
      ∃ Γ : ColouredGraph C σ U, Γ.toGraphData = placed D p
  swap
  · exact ⟨0, mem_of_superset (inter_mem hT (sameIn_mem_nearby F _))
      fun p hp Γ hΓ => absurd ⟨p, hp.1, hp.2, Γ, hΓ⟩ hex⟩
  obtain ⟨p₀, hp₀, hs₀, Γ₀, hΓ₀⟩ := hex
  refine ⟨f Γ₀, mem_of_superset (inter_mem hT (sameIn_mem_nearby F _)) fun p₁ hp₁ Γ₁ hΓ₁ => ?_⟩
  let p : Bool → (Fin D.numVertices → S) × (Fin D.numEdges → ℝ → S) := fun x => cond x p₁ p₀
  let Γ : Bool → ColouredGraph C σ U := fun x => cond x Γ₁ Γ₀
  have hΓ : ∀ x, (Γ x).toGraphData = placed D (p x) := by rintro (_ | _); exacts [hΓ₀, hΓ₁]
  have hp : ∀ x, p x ∈ T := by rintro (_ | _); exacts [hp₀, hp₁.1]
  have hs : ∀ x y, SameIn F (p x) (p y) := fun x y => by
    have h : ∀ x, SameIn F (D.vertex, D.edge) (p x) := by rintro (_ | _); exacts [hs₀, hp₁.2]
    exact (h x).symm.trans (h y)
  have hpl : ∀ x e, ∀ i < N,
      PL.IsPLMap 𝓘(ℝ, ℂ) ((Icc ((i : ℝ) / N) ((i + 1) / N)).domRestrict ((p x).2 e)) := by
    intro x e i hi
    have h := (Γ x).isPLPath
    rw [hΓ] at h
    exact isPLMap_mono (h e) (Icc_subset_Icc (by positivity)
      ((div_le_one (Nat.cast_pos.2 hN0)).2 (by exact_mod_cast hi)))
  obtain ⟨q, H, hH, hqv, hqw, hqq, hqp⟩ := exists_hybrids hN0 hFr (fun e i hi =>
    subset_union_left.trans (hBU e i hi)) hΓ (fun x => (hTp _ (hp x)).1) fun x y e i hi => by
      by_cases hxy : EqOn ((p x).2 e) ((p y).2 e) (Icc (i / N) ((i + 1) / N))
      · exact ⟨(p x).2 e, hpl x e i hi, injOn_window hN (hΓ x) e hi, eqOn_refl _ _,
          hxy.mono (Icc_subset_Icc (by gcongr; linarith) le_rfl),
          (hTp _ (hp x)).1.middle e i hi, fun _ => eqOn_refl _ _⟩
      · obtain ⟨γ, h1, h2, h3, h4, h5⟩ := (hTp _ (hp x)).2 _ (hp y) e i hi (hpl x e i hi)
          (injOn_window hN (hΓ x) e hi) (hpl y e i hi) (injOn_window hN (hΓ y) e hi)
        exact ⟨γ, h1, h2, h3, h4, h5, fun h => absurd h hxy⟩
  -- the centres, and the hybrids that follow the second graph at some of them
  let K : Finset (Fin D.numVertices ⊕ Fin D.numEdges × ℕ) :=
    Finset.univ.image .inl ∪ (Finset.univ ×ˢ (Finset.range N).erase 0).image .inr
  have hvK : ∀ v, .inl v ∈ K := fun v =>
    Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ v))
  have hK : ∀ e, ∀ i ≤ N, centre D N e i ∈ K := fun e i hi => by
    unfold centre
    split_ifs with h1 h2
    · exact hvK _
    · exact hvK _
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (by simp; omega))
  let b : Finset (Fin D.numVertices ⊕ Fin D.numEdges × ℕ) →
      Fin D.numVertices ⊕ Fin D.numEdges × ℕ → Bool := fun s c => decide (c ∈ s)
  have hqV : ∀ s v, (q (b s)).1 v ∈ V v := fun s v => by
    rw [hqv]
    exact (hTp _ (hp _)).1.vertex v
  have flip : ∀ s ⊆ K, f (H (b s)) = f (H (b ∅)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact fun _ => rfl
    | insert c s hc ih =>
      intro hs'
      obtain ⟨hcK, hsK⟩ := Finset.insert_subset_iff.1 hs'
      rw [← ih hsK]
      have hdisc : ∃ j g, IsFrameDisc σ (cond j W (interior F)) D N V A B c g := by
        rcases Finset.mem_union.1 hcK with h | h
        · obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 h
          exact hdv v
        · obtain ⟨⟨e, i⟩, hi, rfl⟩ := Finset.mem_image.1 h
          simp only [Finset.mem_product, Finset.mem_univ, Finset.mem_erase, Finset.mem_range,
            true_and] at hi
          exact hde e i hi.2 (Nat.pos_of_ne_zero hi.1)
      have hb : ∀ c', c' ≠ c → b (insert c s) c' = b s c' := fun c' h => by simp [b, h]
      obtain ⟨_ | _, g, hg⟩ := hdisc
      · -- in the set `F` the two graphs coincide
        have hgF : g '' interior (centredBox squareCentre (1 / 8)) ⊆ F := by
          rintro _ ⟨z, hz, rfl⟩
          exact interior_subset (hg.isEmbeddedDisc.mapsTo
            (openUnitSquare_subset (interior_centredBox_subset hz)))
        refine hf.eq_of_eqOn (hH _) (hH _) (fun v => ?_) fun e t ht => ?_
        · rw [hqv, hqv]
          by_cases h : .inl v = c
          · exact ((hs _ _).1 v (.inl (hgF (hg.vertex v h.symm ((hTp _ (hp _)).1.vertex v))))).symm
          · rw [hb _ h]
        · obtain ⟨i, hi, hti⟩ := exists_window hN0 ht
          by_cases h : centre D N e i ≠ c ∧ centre D N e (i + 1) ≠ c
          · exact hqq _ _ e i hi (hb _ h.1) (hb _ h.2) hti
          have hw : frameWindow A B e i ⊆ F := by
            rcases not_and_or.1 h with h | h
            · exact (hg.window e i hi false (not_not.1 h)).trans hgF
            · exact (hg.window e i hi true (not_not.1 h)).trans hgF
          have heq : ∀ x y, EqOn ((p x).2 e) ((p y).2 e) (Icc (i / N) ((i + 1) / N)) :=
            fun x y u hu => ((hs y x).2 e u (Icc_subset_Icc (by positivity) ((div_le_one
              (Nat.cast_pos.2 hN0)).2 (by exact_mod_cast hi)) hu)
              (.inl (hw ((hTp _ (hp y)).1.mapsTo_window hi hu))))
          exact (hqp _ e i hi (heq _ _) hti).trans ((heq _ _ hti).trans
            (hqp _ e i hi (heq _ _) hti).symm)
      · exact hf.eq_of_isFrameDisc hC hN0 hg (hH _) (hH _) (hqV _) (hqV _) (hqw _) (hqw _)
          (fun v hv => by rw [hqv, hqv, hb _ hv])
          fun e i hi h1 h2 => hqq _ _ e i hi (hb _ h1) (hb _ h2)
  have hends : ∀ x s, (∀ c ∈ K, b s c = x) → f (Γ x) = f (H (b s)) := fun x s hs =>
    hf.eq_of_eqOn (hΓ x) (hH _) (fun v => by rw [hqv, hs _ (hvK v)]) fun e t ht => by
      obtain ⟨i, hi, hti⟩ := exists_window hN0 ht
      have h1 := hs _ (hK e i hi.le)
      have h2 := hqp (b s) e i hi (by rw [h1, hs _ (hK e (i + 1) hi)]; exact eqOn_refl _ _) hti
      rw [h1] at h2
      exact h2.symm
  exact (hends true K fun c hc => by simp [b, hc]).trans
    ((flip K subset_rfl).trans (hends false ∅ fun c _ => by simp [b]).symm)

end Links5.StringNet
