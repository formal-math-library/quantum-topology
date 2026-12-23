import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.EdgeCusps
import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.LensArc
import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.OpenFace
import Canon.Other.Proofs.Lemmas.Manifold.Marked.DiscStraighten

/-!
# Making two ideal triangulations meet in finitely many points

Some homeomorphism isotopic to the identity carries the interior edges of one triangulation to
curves that meet those of another in finitely many points. Lens arcs give transversality away from
the marked points, and near each of them the two families are straightened in a disc.
-/

noncomputable section

open scoped Manifold Topology
open Set Filter MeasureTheory Metric

namespace Canon

variable {S : MarkedSurface}

namespace MarkedSurface

/-- Motions supported in disjoint sets are put together. -/
theorem exists_isIsotopicToId_combine {κ : Type*} (s : Finset κ) (U : κ → Set S.carrier)
    (φ : κ → (S.carrier ≃ₜ S.carrier)) (hφ : ∀ k ∈ s, IsIsotopicToId (φ k))
    (hfix : ∀ k ∈ s, ∀ x ∉ U k, φ k x = x)
    (hU : ∀ k ∈ s, ∀ l ∈ s, k ≠ l → Disjoint (U k) (U l)) :
    ∃ ψ : S.carrier ≃ₜ S.carrier, IsIsotopicToId ψ ∧
      (∀ x, (∀ k ∈ s, x ∉ U k) → ψ x = x) ∧ ∀ k ∈ s, ∀ x ∈ U k, ψ x = φ k x := by
  classical
  induction s using Finset.induction with
  | empty => exact ⟨Homeomorph.refl _, .refl, fun _ _ => rfl, by simp⟩
  | insert k s hk ih =>
    obtain ⟨ψ, hψ, hψo, hψi⟩ := ih (fun l hl => hφ l (Finset.mem_insert_of_mem hl))
      (fun l hl => hfix l (Finset.mem_insert_of_mem hl))
      fun l hl m hm => hU l (Finset.mem_insert_of_mem hl) m (Finset.mem_insert_of_mem hm)
    have hks := Finset.mem_insert_self k s
    refine ⟨ψ.trans (φ k), hψ.trans (hφ k hks), fun x hx => ?_, fun l hl x hx => ?_⟩
    · show φ k (ψ x) = x
      rw [hψo x fun l hl => hx l (Finset.mem_insert_of_mem hl)]
      exact hfix k hks x (hx k hks)
    show φ k (ψ x) = φ l x
    rcases Finset.mem_insert.1 hl with rfl | hls
    · rw [hψo x fun m hm => disjoint_left.1
        (hU l hks m (Finset.mem_insert_of_mem hm) (ne_of_mem_of_not_mem hm hk).symm) hx]
    · rw [hψi l hls x hx]
      refine hfix k hks _ fun hmem => ?_
      have hin : φ l x ∈ U l := by
        by_contra h
        exact h (by rwa [(φ l).injective (hfix l hl _ h)])
      exact disjoint_left.1 (hU k hks l hl (ne_of_mem_of_not_mem hls hk).symm) hmem hin

end MarkedSurface

namespace IdealTriangulation

variable (T T' : IdealTriangulation S)

/-- At every interior marked point some interior edge ends. -/
lemma exists_interior_edge_end {p : S.carrier} (hp : p ∈ S.marked) (hi : p ∈ S.interior) :
    ∃ i, (T.edge i).IsInterior ∧ (T.edge i 0 = p ∨ T.edge i 1 = p) := by
  classical
  obtain ⟨D, -⟩ := MarkedPointDisc.exists_subset p
    (N := ((S.marked : Set S.carrier) \ {p})ᶜ)
    ((S.marked.finite_toSet.subset sdiff_subset).isClosed.isOpen_compl.mem_nhds (by simp))
    fun x hx hm => by_contra fun h => hx ⟨hm, h⟩
  set C := ⋃ f, T.face f '' stdTriangle
  have hC : IsClosed C := isClosed_iUnion_of_finite fun f =>
    (isCompact_stdTriangle.image_of_continuousOn (T.face_continuousOn f)).isClosed
  have hmem : ∀ t ∈ Ioc (0 : ℝ) D.radius, D.map (t : ℂ) ∈ C := by
    intro t ht
    have htK : (t : ℂ) ∈ D.model ∩ closedBall 0 D.radius := by
      refine ⟨?_, by simpa [abs_of_pos ht.1] using ht.2⟩
      rcases D.cases with ⟨h, -⟩ | ⟨h, -⟩ <;> simp [h]
    rcases T.mem_marked_or_exists_face (D.map t) with h | ⟨f, z, hz, e⟩
    · exact absurd (D.eq_of_marked _ htK h) (by simpa using ht.1.ne')
    · exact mem_iUnion.2 ⟨f, z, hz, e⟩
  have hlim : Tendsto (fun t : ℝ => D.map (t : ℂ)) (𝓝[Ioc 0 D.radius] 0) (𝓝 p) := by
    suffices h : Tendsto (fun t : ℝ => D.map (t : ℂ)) (𝓝[Ioc 0 D.radius] 0) (𝓝 (D.map 0)) by
      rwa [D.map_zero] at h
    refine
        (D.continuousOn_map 0 ⟨D.zero_mem_model, mem_closedBall_self D.radius_pos.le⟩).tendsto.comp
      (tendsto_nhdsWithin_iff.2
          ⟨(Complex.continuous_ofReal.tendsto' 0 0 Complex.ofReal_zero).mono_left
        nhdsWithin_le_nhds, ?_⟩)
    filter_upwards [self_mem_nhdsWithin] with t ht
    refine ⟨?_, by simpa [abs_of_pos ht.1] using ht.2⟩
    rcases D.cases with ⟨h, -⟩ | ⟨h, -⟩ <;> simp [h]
  have hne : (𝓝[Ioc (0 : ℝ) D.radius] 0).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioc D.radius_pos.ne]
    exact left_mem_Icc.2 D.radius_pos.le
  have hpC : p ∈ C := hC.mem_of_tendsto hlim (eventually_mem_nhdsWithin.mono hmem)
  obtain ⟨f, z, hz, e⟩ := mem_iUnion.1 hpC
  obtain ⟨n, rfl⟩ := (T.face_mem_marked_iff hz).1 (e.symm ▸ hp)
  have hend : T.edge (T.side f n) 0 = p ∨ T.edge (T.side f n) 1 = p := by
    have h := T.edge_sideParam f n (left_mem_Icc.2 (zero_le_one' ℝ))
    have hv : sidePath n 0 = stdTriangleVertex n := by simp [sidePath]
    rw [hv, e] at h
    rcases (T.sideParam_bijOn_and_ends f n).2 with ⟨a, -⟩ | ⟨a, -⟩ <;> rw [a] at h
    exacts [.inl h, .inr h]
  refine ⟨_, (T.edge _).isInterior_or_isBoundary.resolve_right fun hb => ?_, hend⟩
  have hsub : (T.edge (T.side f n)).image ⊆ S.boundary := by
    rw [IdealArc.image_eq_closure_inner]
    exact closure_minimal hb
        (ModelWithCorners.isClosed_boundary (I := 𝓡∂ 2) (M := S.carrier) (n := 1)
      one_ne_zero)
  refine (𝓡∂ 2).disjoint_interior_boundary.notMem_of_mem_left hi (hsub ?_)
  rcases hend with h | h
  exacts [⟨0, by simp, h⟩, ⟨1, by simp, h⟩]

/-- **Two triangulations made to cross finitely often**: some isotopy of the surface makes every
interior edge of one meet every interior edge of the other in finitely many points. -/
theorem exists_isIsotopicToId_finite_inter :
    ∃ ψ : S.carrier ≃ₜ S.carrier, MarkedSurface.IsIsotopicToId ψ ∧
      ∀ i j, (T'.edge i).IsInterior → (T.edge j).IsInterior →
        (ψ '' (T'.edge i).inner ∩ (T.edge j).inner).Finite := by
  classical
  choose d hd using T.exists_side_eq
  choose d' hd' using T'.exists_side_eq
  have hhalf : (1 / 2 : ℝ) ∈ Ioc (0 : ℝ) (1 / 2) := by norm_num
  -- the system of the moved triangulation
  let A : {i // (T'.edge i).IsInterior} × Bool → IdealArc S := fun x =>
    if x.2 then T'.lensArc (d' x.1.1).1 (d' x.1.1).2 hhalf else T'.edge x.1.1
  choose N hN hNfin using fun j => T.exists_null_lensArc_finite (d j).1 (d j).2 A
  obtain ⟨c₁, hc₁, hc₁N⟩ : ∃ c ∈ Ioo (0 : ℝ) (1 / 2), c ∉ ⋃ j, N j := by
    by_contra! h
    simpa [Real.volume_Ioo] using measure_mono_null h (measure_iUnion_null hN)
  obtain ⟨c₂, hc₂, hc₂N⟩ : ∃ c ∈ Ioo (0 : ℝ) c₁, c ∉ ⋃ j, N j := by
    by_contra! h
    simpa [Real.volume_Ioo, hc₁.1.not_ge] using measure_mono_null h (measure_iUnion_null hN)
  have hc₁' : c₁ ∈ Ioc (0 : ℝ) (1 / 2) := ⟨hc₁.1, hc₁.2.le⟩
  have hc₂' : c₂ ∈ Ioc (0 : ℝ) (1 / 2) := ⟨hc₂.1, (hc₂.2.trans hc₁.2).le⟩
  -- the system standing for the fixed triangulation
  let B : {j // (T.edge j).IsInterior} × Bool → IdealArc S := fun x =>
    if x.2 then T.lensArc (d x.1.1).1 (d x.1.1).2 hc₂' else T.lensArc (d x.1.1).1 (d x.1.1).2 hc₁'
  have hAint : ∀ x, (A x).IsInterior := by
    rintro ⟨⟨i, hi⟩, b⟩; cases b
    exacts [hi, T'.isInterior_lensArc _ _ hhalf]
  have hBint : ∀ x, (B x).IsInterior := by
    rintro ⟨⟨j, hj⟩, b⟩; cases b
    exacts [T.isInterior_lensArc _ _ hc₁', T.isInterior_lensArc _ _ hc₂']
  have hAd : Pairwise fun x y => Disjoint (A x).inner (A y).inner := by
    rintro ⟨⟨i, hi⟩, b⟩ ⟨⟨j, hj⟩, b'⟩ hne
    cases b <;> cases b' <;> simp only [A, Bool.false_eq_true, if_false, if_true]
    · exact T'.edge_disjoint fun e => hne (by subst e; rfl)
    · exact (T'.edge_face_disjoint i _).mono_right
        ((T'.lensArc_inner_subset _ _ hhalf).trans (image_mono fun z hz => hz.1))
    · exact ((T'.edge_face_disjoint j _).mono_right
        ((T'.lensArc_inner_subset _ _ hhalf).trans (image_mono fun z hz => hz.1))).symm
    · refine T'.disjoint_lensArc_inner _ _ hhalf hhalf (.inl fun e => hne ?_)
      obtain rfl : i = j := by rw [← hd' i, ← hd' j, (Prod.ext_iff.1 e).1, (Prod.ext_iff.1 e).2]
      rfl
  have hBd : Pairwise fun x y => Disjoint (B x).inner (B y).inner := by
    rintro ⟨⟨i, hi⟩, b⟩ ⟨⟨j, hj⟩, b'⟩ hne
    have hdd : i ≠ j → ((d i).1, (d i).2) ≠ ((d j).1, (d j).2) := fun h e => h <| by
      rw [← hd i, ← hd j, (Prod.ext_iff.1 e).1, (Prod.ext_iff.1 e).2]
    cases b <;> cases b' <;> simp only [B, Bool.false_eq_true, if_false, if_true]
    · exact T.disjoint_lensArc_inner _ _ hc₁' hc₁' (.inl (hdd fun e => hne (by subst e; rfl)))
    · exact T.disjoint_lensArc_inner _ _ hc₁' hc₂' (.inr hc₂.2.ne')
    · exact T.disjoint_lensArc_inner _ _ hc₂' hc₁' (.inr hc₂.2.ne)
    · exact T.disjoint_lensArc_inner _ _ hc₂' hc₂' (.inl (hdd fun e => hne (by subst e; rfl)))
  have hABfin : ∀ x y u v, Icc u v ⊆ Ioo 0 1 → (Icc u v ∩ A x ⁻¹' (B y).inner).Finite := by
    rintro x ⟨⟨j, hj⟩, b⟩ u v huv
    cases b
    · exact hNfin j hc₁' (fun h => hc₁N (mem_iUnion.2 ⟨j, h⟩)) x u v huv
    · exact hNfin j hc₂' (fun h => hc₂N (mem_iUnion.2 ⟨j, h⟩)) x u v huv
  set avoid : Set S.carrier := (⋃ x, (A x).inner) ∩ ⋃ y, (B y).inner with havoid
  have hav : avoid.Countable := by
    have hsub : avoid ⊆ ⋃ (x) (y) (n : ℕ), A x '' (Icc ((n : ℝ) + 2)⁻¹ (1 - ((n : ℝ) + 2)⁻¹) ∩
        A x ⁻¹' (B y).inner) := by
      rintro z ⟨h₁, h₂⟩
      obtain ⟨x, t, ht, rfl⟩ := mem_iUnion.1 h₁
      obtain ⟨y, hy⟩ := mem_iUnion.1 h₂
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (lt_min ht.1 (sub_pos.2 ht.2))
      have hle : ((n : ℝ) + 2)⁻¹ ≤ 1 / ((n : ℝ) + 1) := by
        rw [one_div]; exact inv_anti₀ (by positivity) (by linarith)
      refine mem_iUnion.2 ⟨x, mem_iUnion.2 ⟨y, mem_iUnion.2 ⟨n, t, ⟨⟨?_, ?_⟩, hy⟩, rfl⟩⟩⟩
      · linarith [min_le_left t (1 - t)]
      · linarith [min_le_right t (1 - t)]
    refine (countable_iUnion fun x => countable_iUnion fun y => countable_iUnion fun n =>
      ((hABfin x y _ _ fun t ht => ?_).image _).countable).mono hsub
    have : (0 : ℝ) < ((n : ℝ) + 2)⁻¹ := by positivity
    exact ⟨lt_of_lt_of_le this ht.1, lt_of_le_of_lt ht.2 (by linarith)⟩
  -- small discs with good radii around the marked points
  let AB := Sum.elim A B
  obtain ⟨U, hU, hUd⟩ := (S.marked.finite_toSet).t2_separation
  set mids : Set S.carrier := range fun x => AB x (1 / 2)
  have hdisc : ∀ p : S.marked, ∃ (D : MarkedPointDisc p.1) (r : ℝ), D.IsGoodRadius AB avoid r ∧
      D.openDisc r ⊆ U p ∧ ∀ x, AB x (1 / 2) ∉ D.openDisc r := by
    rintro ⟨p, hp⟩
    have hcl : IsClosed (((S.marked : Set S.carrier) \ {p}) ∪ mids) :=
      ((S.marked.finite_toSet.subset sdiff_subset).union (finite_range _)).isClosed
    have hmem : p ∈ U p ∩ (((S.marked : Set S.carrier) \ {p}) ∪ mids)ᶜ := by
      refine ⟨(hU p).1, ?_⟩
      rintro (h | ⟨x, hx⟩)
      · exact h.2 rfl
      · have e : AB x (1 / 2) = p := hx
        exact (AB x).notMem_marked (1 / 2) (by norm_num) (by rw [e]; exact hp)
    obtain ⟨D, hD⟩ := MarkedPointDisc.exists_subset p
      (((hU p).2.inter hcl.isOpen_compl).mem_nhds hmem)
      fun x hx hm => by_contra fun h => hx.2 (.inl ⟨hm, h⟩)
    obtain ⟨r, hr⟩ := D.exists_isGoodRadius hp AB hav
    have hsub : D.openDisc r ⊆ D.map '' (D.model ∩ closedBall 0 D.radius) :=
      image_mono (MarkedPointDisc.ball_subset hr.le_radius)
    exact ⟨D, r, hr, fun x hx => (hD (hsub hx)).1,
      fun x hx => (hD (hsub hx)).2 (.inr (mem_range_self x))⟩
  choose D r hgood hDU hmid using hdisc
  have hdd : ∀ p q : S.marked, p ≠ q → Disjoint ((D p).openDisc (r p)) ((D q).openDisc (r q)) :=
    fun p q h => (hUd p.2 q.2 (Subtype.coe_injective.ne h)).mono (hDU p) (hDU q)
  obtain ⟨φE, hφE, hlens⟩ := T.exists_lensArcs_to_edges d hd (fun _ => c₁) fun _ => hc₁'
  obtain ⟨φA, hφA, hlensA⟩ := T'.exists_lensArcs_to_edges d' hd' (fun _ => 1 / 2) fun _ => hhalf
  obtain ⟨φB, hφB, hlensB⟩ := T.exists_lensArcs_to_edges d hd (fun _ => c₂) fun _ => hc₂'
  have hendsA : ∀ i, (T'.edge i).IsInterior → ∀ p, T'.edge i 0 = p ∨ T'.edge i 1 = p →
      ∃ b : Bool, T'.lensArc (d' i).1 (d' i).2 hhalf (if b then 1 else 0) = p := fun i hi p he => by
    have h := IdealArc.IsIsotopic.ends_eq (IdealArc.IsIsotopic.of_isotopicToId hφA (hlensA i hi))
    have hp : p ∈ ({T'.edge i 0, T'.edge i 1} : Set S.carrier) :=
      he.elim (fun e => e ▸ mem_insert _ _) fun e => e ▸ mem_insert_of_mem _ rfl
    rcases h.symm.subset hp with e | e
    exacts [⟨false, by simpa using e.symm⟩, ⟨true, by simpa using (mem_singleton_iff.1 e).symm⟩]
  have hendsB : ∀ {c : ℝ} (hc : c ∈ Ioc (0 : ℝ) (1 / 2)) (φ : S.carrier ≃ₜ S.carrier),
      MarkedSurface.IsIsotopicToId φ → ∀ j,
      φ '' (T.lensArc (d j).1 (d j).2 hc).inner = (T.edge j).inner → ∀ p,
      T.edge j 0 = p ∨ T.edge j 1 = p →
      ∃ b : Bool, T.lensArc (d j).1 (d j).2 hc (if b then 1 else 0) = p :=
      fun hc φ hφ j hφj p he => by
    have h := IdealArc.IsIsotopic.ends_eq (IdealArc.IsIsotopic.of_isotopicToId hφ hφj)
    have hp : p ∈ ({T.edge j 0, T.edge j 1} : Set S.carrier) :=
      he.elim (fun e => e ▸ mem_insert _ _) fun e => e ▸ mem_insert_of_mem _ rfl
    rcases h.symm.subset hp with e | e
    exacts [⟨false, by simpa using e.symm⟩, ⟨true, by simpa using (mem_singleton_iff.1 e).symm⟩]
  -- straightening in each disc
  have hA : ∀ p : S.marked, _ := fun p => MarkedPointDisc.IsGoodRadius.exists_straighten (a := A)
    (avoid := avoid) (D := D p) (r := r p) ⟨(hgood p).pos, (hgood p).le_radius,
      fun x => (hgood p).finite (.inl x), fun x => (hgood p).crossing (.inl x),
      (hgood p).avoid_rim⟩ p.2 hAint hAd (fun x => hmid p (.inl x)) fun hi => by
    obtain ⟨i, hi', he⟩ := T'.exists_interior_edge_end p.2 hi
    obtain ⟨b, hb⟩ := hendsA i hi' p he
    rcases he with he | he
    · exact ⟨((⟨i, hi'⟩, false), false), ((⟨i, hi'⟩, true), b), by simp, by simpa [A] using he,
        by simpa [A] using hb⟩
    · exact ⟨((⟨i, hi'⟩, false), true), ((⟨i, hi'⟩, true), b), by simp, by simpa [A] using he,
        by simpa [A] using hb⟩
  have hB : ∀ p : S.marked, _ := fun p => MarkedPointDisc.IsGoodRadius.exists_straighten (a := B)
    (avoid := avoid) (D := D p) (r := r p) ⟨(hgood p).pos, (hgood p).le_radius,
      fun x => (hgood p).finite (.inr x), fun x => (hgood p).crossing (.inr x),
      (hgood p).avoid_rim⟩ p.2 hBint hBd (fun x => hmid p (.inr x)) fun hi => by
    obtain ⟨j, hj, he⟩ := T.exists_interior_edge_end p.2 hi
    obtain ⟨b, hb⟩ := hendsB hc₁' φE hφE j (hlens j hj) p he
    obtain ⟨b', hb'⟩ := hendsB hc₂' φB hφB j (hlensB j hj) p he
    exact ⟨((⟨j, hj⟩, false), b), ((⟨j, hj⟩, true), b'), by simp, by simpa [B] using hb,
      by simpa [B] using hb'⟩
  choose φa ua na Pa hua hφa hfa hPa hPa' hsa using hA
  choose φb ub nb Pb hub hφb hfb hPb hPb' hsb using hB
  obtain ⟨hA', hhA, hhAo, hhAi⟩ := MarkedSurface.exists_isIsotopicToId_combine Finset.univ
    (fun p => (D p).openDisc (r p)) φa (fun p _ => hφa p) (fun p _ => hfa p)
    fun p _ q _ h => hdd p q h
  obtain ⟨hB', hhB, hhBo, hhBi⟩ := MarkedSurface.exists_isIsotopicToId_combine Finset.univ
    (fun p => (D p).openDisc (r p)) φb (fun p _ => hφb p) (fun p _ => hfb p)
    fun p _ q _ h => hdd p q h
  -- the two straightened systems meet finitely often
  have key : ∀ x y, (hA' '' (A x).inner ∩ hB' '' (B y).inner).Finite := by
    intro x y
    have hsplit : ∀ (h : S.carrier ≃ₜ S.carrier) (φ : S.marked → (S.carrier ≃ₜ S.carrier)),
        (∀ z, (∀ p ∈ (Finset.univ : Finset S.marked), z ∉ (D p).openDisc (r p)) → h z = z) →
        (∀ p ∈ (Finset.univ : Finset S.marked), ∀ z ∈ (D p).openDisc (r p), h z = φ p z) →
        (∀ p, ∀ z ∉ (D p).openDisc (r p), φ p z = z) → ∀ w,
        ((∀ p, h w ∉ (D p).openDisc (r p)) → h w = w) ∧
        ∀ p, h w ∈ (D p).openDisc (r p) → h w = φ p w := by
      intro h φ ho hi hf w
      by_cases hw : ∃ q, w ∈ (D q).openDisc (r q)
      · obtain ⟨q, hq⟩ := hw
        have hin : h w ∈ (D q).openDisc (r q) := by
          rw [hi q (Finset.mem_univ q) w hq]
          by_contra hn
          exact hn (by rwa [(φ q).injective (hf q _ hn)])
        refine ⟨fun hn => absurd hin (hn q), fun p hp => ?_⟩
        obtain rfl : p = q := by_contra fun hne => disjoint_left.1 (hdd p q hne) hp hin
        exact hi p (Finset.mem_univ p) w hq
      · push Not at hw
        have e := ho w fun p _ => hw p
        exact ⟨fun _ => e, fun p hp => absurd (e ▸ hp) (hw p)⟩
    set K := Icc (0 : ℝ) 1 ∩ A x ⁻¹' (⋃ p, (D p).openDisc (r p))ᶜ
    obtain ⟨u, v, huv, hK⟩ : ∃ u v, Icc u v ⊆ Ioo (0 : ℝ) 1 ∧ K ⊆ Icc u v := by
      have hKc : IsCompact K := isCompact_Icc.of_isClosed_subset
        ((A x).continuousOn.preimage_isClosed_of_isClosed isClosed_Icc
          (isOpen_iUnion fun p => (D p).isOpen_image _ (hgood p).le_radius).isClosed_compl)
        inter_subset_left
      have hKI : K ⊆ Ioo 0 1 := by
        rintro t ⟨ht, htn⟩
        rcases eq_endpoints_or_mem_Ioo_of_mem_Icc ht with rfl | rfl | h
        on_goal 3 => exact h
        · exact (htn (mem_iUnion.2 ⟨⟨_, (A x).zero_mem⟩, 0, ⟨(D _).zero_mem_model,
            mem_ball_self (hgood _).pos⟩, (D _).map_zero⟩)).elim
        · exact (htn (mem_iUnion.2 ⟨⟨_, (A x).one_mem⟩, 0, ⟨(D _).zero_mem_model,
            mem_ball_self (hgood _).pos⟩, (D _).map_zero⟩)).elim
      rcases K.eq_empty_or_nonempty with hKe | hne
      · exact ⟨1 / 2, 1 / 2, by simp; norm_num, by rw [hKe]; exact empty_subset _⟩
      · exact ⟨sInf K, sSup K, Icc_subset_Ioo (hKI (hKc.sInf_mem hne)).1
          (hKI (hKc.sSup_mem hne)).2, subset_Icc_csInf_csSup hKc.bddBelow hKc.bddAbove⟩
    have hinside : ∀ p : S.marked, (φa p '' (⋃ x, (A x).inner) ∩
        φb p '' (⋃ y, (B y).inner) ∩ (D p).openDisc (r p)).Finite := by
      intro p
      have hn : nb p = na p := (hub p).power_eq (hua p)
      refine ((hPa p).biUnion fun q hq => (hPb p).biUnion fun q' hq' =>
        MarkedPointDisc.finite_straight_inter (hgood p).pos (hgood p).le_radius (hua p) (hn ▸ hub p)
          (hPa' p q hq) (hn ▸ hPb' p q' hq') (hgood p).avoid_rim).subset ?_
      rintro z ⟨⟨hz₁, hz₂⟩, hzD⟩
      obtain ⟨q, hq, hzq⟩ := mem_iUnion₂.1 (hsa p ⟨hz₁, hzD⟩)
      obtain ⟨q', hq', hzq'⟩ := mem_iUnion₂.1 (hsb p ⟨hz₂, hzD⟩)
      exact mem_iUnion₂.2 ⟨q, hq, mem_iUnion₂.2 ⟨q', hq', hzq, hn ▸ hzq'⟩⟩
    refine (((hABfin x y u v huv).image (A x)).union (finite_iUnion hinside)).subset ?_
    rintro _ ⟨⟨a, ha, rfl⟩, b, hb, hbe⟩
    by_cases hin : ∃ p, hA' a ∈ (D p).openDisc (r p)
    · obtain ⟨p, hp⟩ := hin
      refine .inr (mem_iUnion.2 ⟨p, ⟨?_, ?_⟩, hp⟩)
      · exact ⟨a, mem_iUnion.2 ⟨x, ha⟩, ((hsplit hA' φa hhAo hhAi hfa a).2 p hp).symm⟩
      · exact ⟨b, mem_iUnion.2 ⟨y, hb⟩,
          ((hsplit hB' φb hhBo hhBi hfb b).2 p (hbe.symm ▸ hp)).symm.trans hbe⟩
    · push Not at hin
      have e₁ := (hsplit hA' φa hhAo hhAi hfa a).1 hin
      have e₂ := (hsplit hB' φb hhBo hhBi hfb b).1 fun p => hbe.symm ▸ hin p
      obtain ⟨t, ht, rfl⟩ := ha
      refine .inl ⟨t, ⟨hK ⟨Ioo_subset_Icc_self ht, ?_⟩, ?_⟩, e₁.symm⟩
      · simp only [mem_preimage, mem_compl_iff, mem_iUnion, not_exists]
        exact fun p => e₁ ▸ hin p
      · show A x t ∈ (B y).inner
        rw [← e₁, ← hbe, e₂]; exact hb
  refine ⟨(hA'.trans hB'.symm).trans φE, (hhA.trans hhB.symm).trans hφE, fun i j hi hj => ?_⟩
  refine (((key (⟨i, hi⟩, false) (⟨j, hj⟩, false)).image hB'.symm).image φE).subset ?_
  rintro z ⟨⟨a, ha, rfl⟩, hz⟩
  rw [← hlens j hj] at hz
  obtain ⟨b, hb, e⟩ := hz
  refine ⟨b, ⟨hA' a, ⟨mem_image_of_mem _ (by simpa [A] using ha), b, by simpa [B] using hb, ?_⟩,
    ?_⟩, e⟩
  · rw [show b = hB'.symm (hA' a) from φE.injective e]; simp
  · exact (φE.injective e).symm

end IdealTriangulation

end Canon
