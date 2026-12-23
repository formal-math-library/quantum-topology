/-
Embeddings of half-open cylinders over an interval.
-/
import Canon.Lemmas.Jordan.Annulus
import Canon.Lemmas.Topology.EndProduct.Basic

/-!
# Half-open cylinders over an interval

An embedding of half-open cylinders over intervals leaves a product, and the product structure can
be prescribed over the two end points: this is the Schoenflies theorem.

## Main results

* `EndProduct.exists_isProductAbove_interval`: a product structure over the end points extends.
-/

open Set Topology Jordan
open scoped unitInterval

namespace EndProduct

/-- A bounded open set that is not empty, is disjoint from a Jordan curve and has its frontier in
the curve is the inside of the curve. -/
private theorem inside_eq_of_nonempty {J U : Set ℂ} (hJ : IsJordanCurve J) (hU : IsOpen U)
    (hne : U.Nonempty) (hb : Bornology.IsBounded U) (hfr : frontier U ⊆ J) (hdisj : Disjoint U J) :
    inside J = U := by
  have key {C : Set ℂ} (hC : IsPreconnected C) (hCJ : C ⊆ Jᶜ) (h : (C ∩ U).Nonempty) : C ⊆ U := by
    refine hC.subset_of_closure_inter_subset hU h fun z hz => ?_
    by_contra hzU
    exact hCJ hz.2 (hfr ⟨hz.1, by rwa [hU.interior_eq]⟩)
  have h : U ⊆ inside J := fun z hz => by
    have hzJ : z ∈ Jᶜ := fun h => hdisj.le_bot ⟨hz, h⟩
    exact ⟨hzJ, hb.subset (key isPreconnected_connectedComponentIn (connectedComponentIn_subset _ _)
      ⟨z, mem_connectedComponentIn hzJ, hz⟩)⟩
  exact subset_antisymm (key hJ.isConnected_inside.isPreconnected inside_subset_compl
    (hne.mono fun z hz => ⟨h hz, hz⟩)) h

/-- The half-open cylinder over the interval in the plane. -/
private def plane (p : I × Ioc (0 : ℝ) 1) : ℂ := ⟨p.1, p.2⟩

private theorem isEmbedding_plane : IsEmbedding plane :=
  (Complex.equivRealProdCLM.symm.toHomeomorph.isEmbedding).comp
    (IsEmbedding.subtypeVal.prodMap IsEmbedding.subtypeVal)

/-- **An embedding of half-open cylinders over intervals leaves a product**, and the product
structure can be prescribed over the end points. -/
theorem exists_isProductAbove_interval {j : I × Ioc (0 : ℝ) 1 → I × Ioc (0 : ℝ) 1}
    (hj : IsEndEmbedding j) (hs : ∀ q, (j q).1 ∈ ({0, 1} : Set I) → q.1 ∈ ({0, 1} : Set I))
    {Φ₀ : I × I → I × Ioc (0 : ℝ) 1} (h₀ : IsProductAbove j {0, 1} Φ₀) :
    ∃ Φ, IsProductAbove j univ Φ ∧ EqOn Φ Φ₀ ({0, 1} ×ˢ univ) := by
  -- the bottom, in the direction of the top
  obtain ⟨τ, hτ0, hτ1⟩ : ∃ τ : I ≃ₜ I, j (τ 0, ⟨1, one_pos, le_rfl⟩) = Φ₀ (0, 0) ∧
      j (τ 1, ⟨1, one_pos, le_rfl⟩) = Φ₀ (1, 0) := by
    have key (x : I) (hx : x ∈ ({0, 1} : Set I)) :
        ∃ y ∈ ({0, 1} : Set I), j (y, ⟨1, one_pos, le_rfl⟩) = Φ₀ (x, 0) := by
      obtain ⟨h1, ⟨y, t⟩, ht, e⟩ := h₀.image_zero.le ⟨(x, 0), ⟨hx, rfl⟩, rfl⟩
      obtain rfl : t = ⟨1, one_pos, le_rfl⟩ := Subtype.ext ht
      exact ⟨y, hs _ (by rw [e]; exact h1.1), e⟩
    obtain ⟨y, hy, e⟩ := key 0 (by simp)
    obtain ⟨y', hy', e'⟩ := key 1 (by simp)
    have hne : y ≠ y' := by
      rintro rfl
      simpa using h₀.injOn (by simp) (by simp) (e.symm.trans e')
    rcases hy with rfl | rfl <;> rcases hy' with rfl | rfl
    · exact absurd rfl hne
    · exact ⟨Homeomorph.refl _, e, e'⟩
    · exact ⟨unitInterval.symmHomeomorph, by simpa using e, by simpa using e'⟩
    · exact absurd rfl hne
  set b : ℝ → I × Ioc (0 : ℝ) 1 := fun x => j (τ (projIcc 0 1 zero_le_one x), ⟨1, one_pos, le_rfl⟩)
  set l : ℝ → I × Ioc (0 : ℝ) 1 := fun y => Φ₀ (0, projIcc 0 1 zero_le_one y)
  set r : ℝ → I × Ioc (0 : ℝ) 1 := fun y => Φ₀ (1, projIcc 0 1 zero_le_one y)
  set t : ℝ → I × Ioc (0 : ℝ) 1 := fun x => (projIcc 0 1 zero_le_one x, ⟨1, one_pos, le_rfl⟩)
  have hside {x : I} (hx : x ∈ ({0, 1} : Set I)) :
      Continuous fun y : ℝ => Φ₀ (x, projIcc 0 1 zero_le_one y) :=
    h₀.continuousOn.comp_continuous (by fun_prop) fun y => ⟨hx, trivial⟩
  have hproj {x y : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1)
      (e : projIcc (0 : ℝ) 1 zero_le_one x = projIcc 0 1 zero_le_one y) : x = y := by
    rw [projIcc_of_mem _ hx, projIcc_of_mem _ hy] at e
    exact congrArg Subtype.val e
  have hp0 : projIcc (0 : ℝ) 1 zero_le_one 0 = 0 := projIcc_left _
  have hp1 : projIcc (0 : ℝ) 1 zero_le_one 1 = 1 := projIcc_right _
  have h00 : b 0 = l 0 := by simpa [b, l, hp0] using hτ0
  have h10 : b 1 = r 0 := by simpa [b, r, hp0, hp1] using hτ1
  have h01 : t 0 = l 1 := by simpa [t, l, hp0, hp1] using (h₀.apply_one 0 (by simp)).symm
  have h11 : t 1 = r 1 := by simpa [t, r, hp1] using (h₀.apply_one 1 (by simp)).symm
  have hbi : InjOn b (Icc 0 1) := fun x hx y hy e => hproj hx hy
    (τ.injective (congrArg Prod.fst (hj.isClosedEmbedding.injective e)))
  have hti : InjOn t (Icc 0 1) := fun x hx y hy e => hproj hx hy (congrArg Prod.fst e)
  have hsi {x y : I} (hx : x ∈ ({0, 1} : Set I)) (hy : y ∈ ({0, 1} : Set I)) {u v : I}
      (e : Φ₀ (x, u) = Φ₀ (y, v)) : x = y ∧ u = v :=
    Prod.ext_iff.1 (h₀.injOn ⟨hx, trivial⟩ ⟨hy, trivial⟩ e)
  have hbot {x : I} (hx : x ∈ ({0, 1} : Set I)) {u : I} {y : I}
      (e : j (y, ⟨1, one_pos, le_rfl⟩) = Φ₀ (x, u)) : u = 0 := by
    obtain ⟨⟨x', u'⟩, ⟨hx', hu'⟩, e'⟩ := h₀.image_zero.ge
      ⟨⟨(h₀.image_eq.le ⟨(x, u), ⟨hx, trivial⟩, rfl⟩).1.1, trivial⟩, _, rfl, e⟩
    rw [← (hsi hx' hx e').2]
    exact hu'
  have htop {x : I} (hx : x ∈ ({0, 1} : Set I)) {u : I} {y : I}
      (e : (y, ⟨1, one_pos, le_rfl⟩) = Φ₀ (x, u)) : y = x ∧ u = 1 := by
    have hy : y ∈ ({0, 1} : Set I) := by
      have := (h₀.image_eq.le ⟨(x, u), ⟨hx, trivial⟩, rfl⟩).1.1
      rwa [← e] at this
    have := hsi hx hy (e.symm.trans (h₀.apply_one y hy).symm)
    exact ⟨this.1.symm, this.2⟩
  have h1' : (1 : I) ∈ ({0, 1} : Set I) := by simp
  have hbx (x : I) : b x = j (τ x, ⟨1, one_pos, le_rfl⟩) := by simp only [b, projIcc_val]
  have htx (x : I) : t x = (x, ⟨1, one_pos, le_rfl⟩) := by simp only [t, projIcc_val]
  have hsx (x u : I) : Φ₀ (x, projIcc 0 1 zero_le_one (u : ℝ)) = Φ₀ (x, u) := by
    rw [projIcc_val]
  have h0 : (0 : I) ∈ ({0, 1} : Set I) := by simp
  have m0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have m1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have hB := continuousOn_squareGlue (b := b) (l := l) (r := r) (t := t)
    (Continuous.continuousOn (hj.isClosedEmbedding.continuous.comp (by fun_prop)))
    (hside h0).continuousOn (hside h1').continuousOn (Continuous.continuousOn (by fun_prop))
    h00 h10 h01 h11
  have hBi := injOn_squareGlue hbi (fun x hx y hy e => hproj hx hy (hsi h0 h0 e).2)
    (fun x hx y hy e => hproj hx hy (hsi h1' h1' e).2) hti h00 h10 h01 h11
    (by
      rw [disjoint_left]
      rintro _ ⟨x, -, rfl⟩ ⟨y, -, e⟩
      exact (hj.lt_one _).ne (congrArg (fun p => (p.2 : ℝ)) e).symm)
    (by
      rw [disjoint_left]
      rintro _ ⟨x, -, rfl⟩ ⟨y, -, e⟩
      exact zero_ne_one (hsi h1' h0 e).1.symm)
    (by
      refine subset_antisymm ?_ (by rintro _ rfl; exact ⟨⟨0, m0, rfl⟩, ⟨0, m0, h00.symm⟩⟩)
      rintro _ ⟨⟨x, hx, rfl⟩, ⟨y, hy, e⟩⟩
      have := hproj hy m0 ((hbot h0 e.symm).trans hp0.symm)
      rw [mem_singleton_iff, ← e, this, h00])
    (by
      refine subset_antisymm ?_ (by rintro _ rfl; exact ⟨⟨1, m1, rfl⟩, ⟨0, m0, h10.symm⟩⟩)
      rintro _ ⟨⟨x, hx, rfl⟩, ⟨y, hy, e⟩⟩
      have := hproj hy m0 ((hbot h1' e.symm).trans hp0.symm)
      rw [mem_singleton_iff, ← e, this, h10])
    (by
      refine subset_antisymm ?_ (by rintro _ rfl; exact ⟨⟨0, m0, rfl⟩, ⟨1, m1, h01.symm⟩⟩)
      rintro _ ⟨⟨x, hx, rfl⟩, ⟨y, hy, e⟩⟩
      have := hproj hx m0 ((htop h0 e.symm).1.trans hp0.symm)
      rw [mem_singleton_iff, this])
    (by
      refine subset_antisymm ?_ (by rintro _ rfl; exact ⟨⟨1, m1, rfl⟩, ⟨1, m1, h11.symm⟩⟩)
      rintro _ ⟨⟨x, hx, rfl⟩, ⟨y, hy, e⟩⟩
      have := hproj hx m1 ((htop h1' e.symm).1.trans hp1.symm)
      rw [mem_singleton_iff, this])
  have hBr := image_squareGlue h00 h10 h01 h11
  obtain ⟨γ, hγ, hγi, hγr⟩ := isJordanCurve_frontier_unitSquare
  have hmem (ζ) : γ ζ ∈ frontier unitSquare := hγr.le (mem_range_self ζ)
  obtain ⟨H, hHc, hHi, hHr, hH⟩ := schoenflies hγ hγi
    (γ' := fun ζ => plane (squareGlue b l r t (γ ζ)))
    (isEmbedding_plane.continuous.comp (hB.comp_continuous hγ hmem))
    fun ζ ζ' e => hγi (hBi (hmem ζ) (hmem ζ') (isEmbedding_plane.injective e))
  replace hH : ∀ w ∈ frontier unitSquare, H w = plane (squareGlue b l r t w) := by
    rw [← hγr]
    rintro _ ⟨ζ, rfl⟩
    exact hH ζ
  set G := b '' Icc 0 1 ∪ l '' Icc 0 1 ∪ r '' Icc 0 1 ∪ t '' Icc 0 1
  have hΓ : range (fun ζ => plane (squareGlue b l r t (γ ζ))) = plane '' G := by
    rw [← hBr, ← hγr, ← range_comp, ← range_comp]
    rfl
  set R := (j '' {q | (q.2 : ℝ) < 1})ᶜ
  have hR : IsCompact R := hj.isCompact_compl
  have hΦR {x : I} (hx : x ∈ ({0, 1} : Set I)) (u : I) : Φ₀ (x, u) ∈ R :=
    (h₀.image_eq.le ⟨(x, u), ⟨hx, trivial⟩, rfl⟩).2
  have hbR (x) : b x ∈ R := by
    rintro ⟨q, hq, e⟩
    obtain rfl := hj.isClosedEmbedding.injective e
    exact lt_irrefl (1 : ℝ) hq
  have hGR : G ⊆ R := by
    rintro _ (((⟨x, -, rfl⟩ | ⟨x, -, rfl⟩) | ⟨x, -, rfl⟩) | ⟨x, -, rfl⟩)
    · exact hbR x
    · exact hΦR h0 _
    · exact hΦR h1' _
    · rintro ⟨q, -, e⟩
      exact (hj.lt_one q).ne (congrArg (fun p => (p.2 : ℝ)) e)
  have hcell : cell (range fun ζ => plane (squareGlue b l r t (γ ζ))) = plane '' R := by
    have hU : inside (plane '' G) = plane '' (R \ G) := by
      obtain ⟨V, hV, hVj⟩ := isEmbedding_plane.isInducing.isOpen_iff.1
        hj.isClosedEmbedding.isClosed_range.isOpen_compl
      have hUV : plane '' (R \ G) = V ∩ interior unitSquare := by
        rw [interior_unitSquare]
        refine subset_antisymm ?_ fun z hz => ?_
        · rintro _ ⟨p, ⟨hpR, hpG⟩, rfl⟩
          have hj' : p ∉ range j := by
            rintro ⟨q, rfl⟩
            refine hpR ⟨q, q.2.2.2.lt_of_ne fun e => hpG (Or.inl (Or.inl (Or.inl
              ⟨τ.symm q.1, (τ.symm q.1).2, ?_⟩))), rfl⟩
            rw [hbx, τ.apply_symm_apply]
            exact congrArg j (Prod.ext rfl (Subtype.ext e.symm))
          have hp1 : p.1 ∉ ({0, 1} : Set I) := by
            intro h
            obtain ⟨⟨x, u⟩, ⟨rfl | rfl, -⟩, rfl⟩ := h₀.image_eq.ge ⟨⟨h, trivial⟩, hpR⟩
            · exact hpG (Or.inl (Or.inl (Or.inr ⟨u, u.2, hsx _ _⟩)))
            · exact hpG (Or.inl (Or.inr ⟨u, u.2, hsx _ _⟩))
          have hp2 : (p.2 : ℝ) ≠ 1 := fun h => hpG (Or.inr ⟨p.1, p.1.2, by
            rw [htx]
            exact Prod.ext rfl (Subtype.ext h.symm)⟩)
          exact ⟨hVj.ge hj', p.1.2.1.lt_of_ne' fun h => hp1 (Or.inl (Subtype.ext h)),
            p.1.2.2.lt_of_ne fun h => hp1 (Or.inr (Subtype.ext h)), p.2.2.1,
            p.2.2.2.lt_of_ne hp2⟩
        · obtain ⟨h1, h2, h3, h4, h5⟩ := hz
          set p : I × Ioc (0 : ℝ) 1 := (⟨z.re, h2.le, h3.le⟩, ⟨z.im, h4, h5.le⟩) with hp
          have hzp : plane p = z := rfl
          have hj' : p ∉ range j := hVj.le (show plane p ∈ V from h1)
          have hp1 : p.1 ∉ ({0, 1} : Set I) := by
            rintro (h | h)
            · exact h2.ne' (congrArg Subtype.val h)
            · exact h3.ne (congrArg Subtype.val h)
          refine ⟨p, ⟨fun h => hj' (image_subset_range _ _ h), ?_⟩, hzp⟩
          rintro (((⟨x, -, e⟩ | ⟨x, -, e⟩) | ⟨x, -, e⟩) | ⟨x, -, e⟩)
          · exact hj' ⟨_, e⟩
          · exact hp1 (e ▸ (h₀.image_eq.le ⟨(0, _), ⟨h0, trivial⟩, rfl⟩).1.1)
          · exact hp1 (e ▸ (h₀.image_eq.le ⟨(1, _), ⟨h1', trivial⟩, rfl⟩).1.1)
          · exact h5.ne (congrArg (fun p => (p.2 : ℝ)) e).symm
      refine inside_eq_of_nonempty (hΓ ▸ ⟨_, isEmbedding_plane.continuous.comp
        (hB.comp_continuous hγ hmem),
        fun ζ ζ' e => hγi (hBi (hmem ζ) (hmem ζ') (isEmbedding_plane.injective e)), rfl⟩)
        (hUV ▸ hV.inter isOpen_interior) ?_ ?_ ?_ ?_
      · rw [hUV]
        have hz : (⟨1 / 2, 1⟩ : ℂ) ∈ closure (interior unitSquare) := by
          rw [convex_unitSquare.closure_interior_eq_closure_of_nonempty_interior
            interior_unitSquare_nonempty]
          exact subset_closure ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩
        have hp : ((⟨1 / 2, by norm_num, by norm_num⟩, ⟨1, one_pos, le_rfl⟩) :
            I × Ioc (0 : ℝ) 1) ∉ range j := by
          rintro ⟨q, e⟩
          exact (hj.lt_one q).ne (congrArg (fun p => (p.2 : ℝ)) e)
        exact mem_closure_iff.1 hz V hV (hVj.ge hp)
      · rw [hUV]
        exact isBounded_unitSquare.subset (inter_subset_right.trans interior_subset)
      · rintro z ⟨h1, h2⟩
        rw [(hUV ▸ hV.inter isOpen_interior : IsOpen (plane '' (R \ G))).interior_eq] at h2
        obtain ⟨p, hp, rfl⟩ := closure_minimal (image_mono sdiff_subset)
          (hR.image isEmbedding_plane.continuous).isClosed h1
        exact mem_image_of_mem _ (by_contra fun h => h2 (mem_image_of_mem _ ⟨hp, h⟩))
      · rw [disjoint_left]
        rintro _ ⟨p, hp, rfl⟩ h
        exact hp.2 (isEmbedding_plane.injective.mem_set_image.1 h)
    rw [cell, hΓ, hU, ← image_union, sdiff_union_of_subset hGR]
  have hsq : cell (range γ) = unitSquare := by
    rw [cell, hγr, inside_union_frontier_unitSquare]
  rw [hsq] at hHc hHi hHr
  rw [hcell] at hHr
  have hI (p : I × I) : (⟨p.1, p.2⟩ : ℂ) ∈ unitSquare := ⟨p.1.2.1, p.1.2.2, p.2.2.1, p.2.2.2⟩
  have hex (p : I × I) : ∃ q ∈ R, plane q = H ⟨p.1, p.2⟩ := hHr.le (mem_image_of_mem H (hI p))
  choose Φ hΦR hΦ using hex
  have hΦb (x : I) : Φ (x, 0) = b x := isEmbedding_plane.injective (by
    rw [hΦ, hH _ (by rw [frontier_unitSquare]; exact ⟨hI (x, 0), Or.inl rfl⟩)]
    exact congrArg plane (squareGlue_bottom _))
  have hΦt (x : I) : Φ (x, 1) = t x := isEmbedding_plane.injective (by
    rw [hΦ, hH _ (by rw [frontier_unitSquare]; exact ⟨hI (x, 1), Or.inr (Or.inr (Or.inr rfl))⟩)]
    exact congrArg plane (squareGlue_top h01 h11 _))
  have hΦl (u : I) : Φ (0, u) = l u := isEmbedding_plane.injective (by
    rw [hΦ, hH _ (by rw [frontier_unitSquare]; exact ⟨hI (0, u), Or.inr (Or.inl rfl)⟩)]
    exact congrArg plane (squareGlue_left h00 _))
  have hΦr (u : I) : Φ (1, u) = r u := isEmbedding_plane.injective (by
    rw [hΦ, hH _ (by rw [frontier_unitSquare]; exact ⟨hI (1, u), Or.inr (Or.inr (Or.inl rfl))⟩)]
    exact congrArg plane (squareGlue_right h10 _))
  refine ⟨Φ, ⟨?_, ?_, ?_, fun x _ => (hΦt x).trans (htx x), ?_⟩, ?_⟩
  · refine (isEmbedding_plane.isInducing.continuous_iff.2 ?_).continuousOn
    refine (hHc.comp_continuous (f := fun p : I × I => (⟨p.1, p.2⟩ : ℂ)) ?_ hI).congr
      fun p => (hΦ p).symm
    exact Complex.equivRealProdCLM.symm.continuous.comp
      (show Continuous fun p : I × I => ((p.1 : ℝ), (p.2 : ℝ)) by fun_prop)
  · intro p _ q _ e
    have h := hHi (hI p) (hI q) ((hΦ p).symm.trans ((congrArg plane e).trans (hΦ q)))
    exact Prod.ext (Subtype.ext (congrArg Complex.re h)) (Subtype.ext (congrArg Complex.im h))
  · rw [univ_prod_univ, image_univ, univ_prod_univ, ← compl_eq_univ_sdiff]
    refine subset_antisymm (range_subset_iff.2 hΦR) fun p hp => ?_
    obtain ⟨w, hw, e⟩ := hHr.ge (mem_image_of_mem plane hp)
    refine ⟨(⟨w.re, hw.1, hw.2.1⟩, ⟨w.im, hw.2.2.1, hw.2.2.2⟩), isEmbedding_plane.injective ?_⟩
    rw [hΦ, ← e]
  · rw [univ_prod_univ, univ_inter]
    ext p
    constructor
    · rintro ⟨⟨x, u⟩, ⟨-, rfl⟩, rfl⟩
      exact ⟨_, rfl, ((hΦb x).trans (hbx x)).symm⟩
    · rintro ⟨⟨y, u⟩, hu, rfl⟩
      obtain rfl : u = ⟨1, one_pos, le_rfl⟩ := Subtype.ext hu
      exact ⟨(τ.symm y, 0), ⟨trivial, rfl⟩, by rw [hΦb, hbx, τ.apply_symm_apply]⟩
  · rintro ⟨x, u⟩ ⟨rfl | rfl, -⟩
    · exact (hΦl u).trans (hsx _ _)
    · exact (hΦr u).trans (hsx _ _)

end EndProduct
