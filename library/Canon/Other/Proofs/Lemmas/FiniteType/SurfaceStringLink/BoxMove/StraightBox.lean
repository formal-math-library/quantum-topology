import Canon.Other.Proofs.Lemmas.FiniteType.SurfaceStringLink.BoxMove.CableAlgebra
import Canon.Other.Proofs.Lemmas.FiniteType.SurfaceStringLink.BoxMove.Pullback
import Canon.Other.Proofs.Lemmas.FiniteType.SurfaceStringLink.BoxMove.StuffChart
import Canon.Other.Proofs.Lemmas.FiniteType.SurfaceStringLink.BoxMove.WideBox

/-!
# A glued move in a straight box

A box on a tangle, pulled back through a side from a gluing, is pierced near the
obstacles by other arcs of the glued tangle. Near a regular height these become straight slots:
there the move glued in is a move in a box in which the obstacles are cabled.

## Main results

* `Canon.SlabTangle.exists_straightBox`
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter Function
open Real (smoothTransition)

namespace Canon.SlabTangle

open PlaneMotion (rect slots slotPoint point shadow)
open BraidGroup (IsCableLayout)

/-- Three-space. -/
private abbrev V := EuclideanSpace ℝ (Fin 3)

variable {n h N : ℕ}

/-- Points to the right of some slots are, with the slots, the slots of a cable layout, at the
offsets `o`. -/
private theorem exists_layout {m : ℕ} {obst : Finset (Fin m)} {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1)
    {S : Finset ℂ} (hS : ∀ s ∈ S, ∃ p ∈ obst, ∃ ρ ∈ Ioo 0 r, s = slotPoint p + (ρ : ℝ)) :
    ∃ (M : ℕ) (π : Fin M → Fin m) (pos : Fin m → Fin M) (o : Fin M → ℝ),
      IsCableLayout obst π pos ∧ (∀ q, o (pos q) = 0) ∧ (∀ a, o a ∈ Ico 0 r) ∧
      (∀ a b, π a = π b → a < b → o a < o b) ∧
      StrictMono (fun a => ((π a : ℕ) : ℝ) + 1 + o a) ∧
      (∀ a, o a ≠ 0 → π a ∈ obst) ∧
      ∀ s, s ∈ S ↔ ∃ a, o a ≠ 0 ∧ s = slotPoint (π a) + (o a : ℝ) := by
  classical
  set R : Finset ℝ :=
    (Finset.univ.image fun p : Fin m => ((p : ℕ) : ℝ) + 1) ∪ S.image Complex.re with hR
  have hcase : ∀ x ∈ R, ∃ p : Fin m, ∃ ρ, x = ((p : ℕ) : ℝ) + 1 + ρ ∧ ρ ∈ Ico 0 r ∧
      (ρ = 0 ∨ p ∈ obst ∧ slotPoint p + (ρ : ℝ) ∈ S) := fun x hx => by
    rcases Finset.mem_union.1 hx with hx | hx
    · obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hx
      exact ⟨p, 0, by simp, ⟨le_rfl, hr⟩, Or.inl rfl⟩
    · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨p, hp, ρ, hρ, rfl⟩ := hS s hs
      exact ⟨p, ρ, by simp [slotPoint], Ioo_subset_Ico_self hρ, Or.inr ⟨hp, hs⟩⟩
  -- a point determines its slot and offset
  have huniq : ∀ {p q : Fin m} {ρ ρ' : ℝ}, ρ ∈ Ico 0 r → ρ' ∈ Ico 0 r →
      ((p : ℕ) : ℝ) + 1 + ρ ≤ ((q : ℕ) : ℝ) + 1 + ρ' → p ≤ q := fun {p q ρ ρ'} h1 h2 hle => by
    by_contra hn
    have : ((q : ℕ) : ℝ) + 1 ≤ (p : ℕ) := by exact_mod_cast Fin.lt_def.1 (not_le.1 hn)
    linarith [h1.1, h2.2]
  set ord := R.orderEmbOfFin rfl
  choose π o ho hor hoS using fun a => hcase (ord a) (R.orderEmbOfFin_mem rfl a)
  have hpm : ∀ q : Fin m, ((q : ℕ) : ℝ) + 1 ∈ R := fun q =>
    Finset.mem_union_left _ (Finset.mem_image_of_mem (fun p : Fin m => ((p : ℕ) : ℝ) + 1)
      (Finset.mem_univ q))
  choose pos hpos using fun q : Fin m =>
    (Finset.range_orderEmbOfFin R rfl).ge (Finset.mem_coe.2 (hpm q))
  have hmono : Monotone π := fun a b hab => huniq (hor a) (hor b)
    (by rw [← ho a, ← ho b]; exact ord.monotone hab)
  have hat : ∀ q, π (pos q) = q ∧ o (pos q) = 0 := fun q => by
    have e := ho (pos q)
    rw [hpos] at e
    have hq : π (pos q) = q :=
      le_antisymm (huniq (hor _) ⟨le_rfl, hr⟩ (by linarith)) (huniq ⟨le_rfl, hr⟩ (hor _)
        (by linarith))
    rw [hq] at e
    exact ⟨hq, by linarith⟩
  have hmin : ∀ a, o a = 0 → pos (π a) = a := fun a ha => ord.injective (by
    rw [hpos, ho a, ha, add_zero])
  refine ⟨_, π, pos, o, ⟨hmono, fun q => (hat q).1, fun a => ?_, fun a ha => hmin a ?_⟩,
    fun q => (hat q).2, hor, fun a b hab hlt => ?_, ?_, fun a ha => ((hoS a).resolve_left ha).1,
    fun s => ⟨fun hs => ?_, fun ⟨a, ha, e⟩ => e ▸ ((hoS a).resolve_left ha).2⟩⟩
  · refine ord.le_iff_le.1 ?_
    rw [hpos, ho a]
    linarith [(hor a).1]
  · exact (hoS a).resolve_right fun h' => ha h'.1
  · have := ord.strictMono hlt
    rw [ho a, ho b, hab] at this
    linarith
  · simpa only [← ho] using ord.strictMono
  · obtain ⟨p, -, ρ, hρ, rfl⟩ := hS s hs
    have hx : ((p : ℕ) : ℝ) + 1 + ρ ∈ R :=
      Finset.mem_union_right _ (Finset.mem_image.2 ⟨_, hs, by simp [slotPoint]⟩)
    obtain ⟨a, ha⟩ := (Finset.range_orderEmbOfFin R rfl).ge (Finset.mem_coe.2 hx)
    have e : ord a = ((p : ℕ) : ℝ) + 1 + ρ := ha
    rw [ho a] at e
    have hp : π a = p := le_antisymm (huniq (hor a) (Ioo_subset_Ico_self hρ) e.le)
      (huniq (Ioo_subset_Ico_self hρ) (hor a) e.ge)
    rw [hp] at e
    have hoa : o a = ρ := by linarith
    exact ⟨a, hoa ▸ hρ.1.ne', by rw [hp, hoa]⟩

/-- A diffeomorphism that is the identity near some point keeps an embedding positive. -/
private theorem isPositiveEmbedding_comp_of_eventually {e : V → V}
    (he : Skein.IsPositiveEmbedding (standardOrientation 3) e) (Φ : V ≃ₘ⟮𝓡 3, 𝓡 3⟯ V) {y₀ : V}
    (hΦ : ∀ᶠ y in 𝓝 y₀, Φ y = y) :
    Skein.IsPositiveEmbedding (standardOrientation 3) (e ∘ Φ) := by
  have hs : ContDiff ℝ ∞ Φ := Φ.contMDiff.contDiff
  have hne : ∀ y, LinearMap.det (fderiv ℝ Φ y).toLinearMap ≠ 0 := fun y => by
    have hb : Injective (fderiv ℝ Φ y) := by
      rw [← mfderiv_eq_fderiv]
      exact (Φ.mfderivToContinuousLinearEquiv (by simp) y).injective
    exact fun h0 => (LinearMap.det_eq_zero_iff_ker_ne_bot.1 h0) (LinearMap.ker_eq_bot.2 hb)
  have hpos : ∀ y, 0 < LinearMap.det (fderiv ℝ Φ y).toLinearMap := fun y => by
    by_contra hn
    have h1 : LinearMap.det (fderiv ℝ Φ y₀).toLinearMap = 1 := by
      rw [(show Φ =ᶠ[𝓝 y₀] id from hΦ).fderiv_eq, fderiv_id]
      exact LinearMap.det_id
    have hc : Continuous fun z => LinearMap.det (fderiv ℝ Φ z).toLinearMap :=
      ContinuousLinearMap.continuous_det.comp (hs.continuous_fderiv (by simp))
    obtain ⟨z, -, hz⟩ := isPreconnected_univ.intermediate_value (mem_univ y) (mem_univ y₀)
      hc.continuousOn ⟨not_lt.1 hn, h1.ge.trans' zero_le_one⟩
    exact hne z hz
  have hΦp := isPositiveEmbedding_of_det_fderiv_pos hs Φ.injective hpos
  exact Skein.isPositiveEmbedding_of_isOrientationPreserving (he.2.1.comp Φ.contMDiff)
    (he.1.injective.comp Φ.injective)
    (he.isOrientationPreserving.comp hΦp.isOrientationPreserving
      (he.2.1.mdifferentiable (by simp)) (Φ.contMDiff.mdifferentiable (by simp)))

/-- A set that meets a box at each height in given points meets it in their tracks. -/
private theorem inter_image_box {M : ℕ} {e : V → V} {A : Set V} {c : Fin M → Prop}
    {T : Fin M → ℝ → ℂ}
    (hT : ∀ m, c m → ∀ z ∈ Icc (-1 : ℝ) 2, point (T m z) z ∈ slotBox M)
    (hA : ∀ x ∈ slotBox M, e x ∈ A ↔ ∃ m, c m ∧ shadow x = T m (x 2)) :
    A ∩ e '' slotBox M = e '' ⋃ (m) (_ : c m), (fun z => point (T m z) z) '' Icc (-1) 2 := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨hy, x, hx, rfl⟩
    obtain ⟨m, hm, e'⟩ := (hA x hx).1 hy
    exact ⟨x, mem_iUnion₂.2 ⟨m, hm, x 2, hx.2.2,
      show point (T m (x 2)) (x 2) = x by rw [← e', PlaneMotion.point_shadow]⟩, rfl⟩
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨m, hm, z, hz, rfl⟩ := mem_iUnion₂.1 hx
    exact ⟨(hA _ (hT m hm z hz)).2 ⟨m, hm, by simp⟩, _, hT m hm z hz, rfl⟩

/-- A move inserted in a wide box on a tangle and glued into a side is, up to isotopy, an
insertion in a straight box with cabled obstacles, at the heights of a short interval. -/
theorem exists_straightBox {σ : SlabTangle n h} {e : V → V}
    (he : Skein.IsPositiveEmbedding (standardOrientation 3) e) {obst : Finset (Fin (N + 2))}
    (hbox : ∀ x ∈ slotMargin (N + 3), e x 2 ∈ Ioo (0 : ℝ) 1 ∧
      (e x ∈ fixedLines n h ↔ ∃ p ∈ obst, x 0 = (p : ℕ) + 1 ∧ x 1 = 0) ∧
      (e x ∈ σ.image ↔ ∃ p ∉ obst, x 0 = (p : ℕ) + 1 ∧ x 1 = 0))
    {b : BraidGroup (N + 2)} (hb : BraidGroup.toPerm b = 1) {X : Fin (N + 2) → Set V}
    (hX : IsInsertion obst b X) {a : ℂ → ℝ → ℂ}
    (hXa : ∀ p : Fin (N + 2), X p = (fun z => point (a (slotPoint p) z) z) '' Icc (-1) 2)
    (hint : ∀ q ∈ slots (N + 2), ∀ z, a q z ∈ rect (N + 2))
    (hconst : ∀ p ∈ obst, ∀ z, a (slotPoint p) z = slotPoint p)
    {r : ℝ} (hr : 0 < r) (hr2 : r ≤ 1 / 2)
    (hfar : ∀ p ∉ obst, ∀ q ∈ obst, ∀ z, r ≤ ‖a (slotPoint p) z - slotPoint q‖)
    {δ₁ : SlabTangle n h} (hδ₁ : IsInserted e obst X σ δ₁) {s : SlabSide n h}
    {G : SlabTangle n h → SlabTangle n h} (hG : s.IsGlue G) :
    ∃ (Γ δ : SlabTangle n h) (M : ℕ) (π : Fin M → Fin (N + 2)) (pos : Fin (N + 2) → Fin M)
      (o : Fin M → ℝ) (F : ℝ → ℝ) (e' : V → V) (c₀ c₁ : ℝ),
      (G σ).IsIsotopic Γ ∧ (G δ₁).IsIsotopic δ ∧ IsCableLayout obst π pos ∧
      (∀ q, o (pos q) = 0) ∧ (∀ m, o m ∈ Ico 0 r) ∧
      (∀ m m', π m = π m' → m < m' → o m < o m') ∧
      ContDiff ℝ ∞ F ∧ StrictMono F ∧ MapsTo F (Icc 0 ((N : ℝ) + 4)) (Icc 0 ((M : ℝ) + 1)) ∧
      (∀ m, F (((π m : ℕ) : ℝ) + 1 + o m) = (m : ℕ) + 1) ∧
      IsInserted e' (obst.image pos) (fun m => (fun z => point
        ⟨F ((a (slotPoint (π m)) z).re + o m), (a (slotPoint (π m)) z).im⟩ z) '' Icc (-1) 2)
        Γ δ ∧
      -1 ≤ c₀ ∧ c₀ < c₁ ∧ c₁ ≤ 2 ∧
      (∀ p, ∀ z ∈ Icc (-1 : ℝ) 2,
        e' (slotLine (pos p) z) = e (slotLine p (c₀ + (c₁ - c₀) * ((z + 1) / 3)))) ∧
      ∀ i, ∀ t ∈ Ioo (0 : ℝ) 1, ∀ p ∉ obst, ∀ z ∈ Icc (-1 : ℝ) 2,
        σ.toFun i t = e (slotLine p z) →
          Γ.toFun i (s.lo + (s.hi - s.lo) * t) = σ.toFun i t := by
  classical
  have heinj : Injective e := he.1.injective
  have hmarg : slotMargin (N + 2) ⊆ slotMargin (N + 3) := fun x hx => by
    obtain ⟨⟨h0, h0'⟩, h1, h2⟩ := hx
    exact ⟨⟨h0, by push_cast at h0' ⊢; linarith⟩, h1, h2⟩
  have hcs : CrossesStraight e obst σ := ⟨fun x hx => (hbox x (hmarg hx)).1,
    fun x hx => (hbox x (hmarg hx)).2.1, fun x hx => (hbox x (hmarg hx)).2.2⟩
  have hcoord : ∀ (v : ℂ) (p : ℕ) (ρ : ℝ),
      v = slotPoint p + (ρ : ℝ) ↔ v.re = (p : ℝ) + 1 + ρ ∧ v.im = 0 := fun v p ρ => by
    simp [Complex.ext_iff, slotPoint]
  have hshadow : ∀ (x : V) (p : ℕ), shadow x = slotPoint p ↔ x 0 = (p : ℝ) + 1 ∧ x 1 = 0 :=
    fun x p => by simp [Complex.ext_iff, shadow, slotPoint]
  have hapart : ∀ {p q : Fin (N + 2)}, p ≠ q →
      1 ≤ ‖slotPoint (p : ℕ) - slotPoint (q : ℕ)‖ := fun {p q} hpq => by
    refine le_trans ?_ (Complex.abs_re_le_norm _)
    rcases Nat.lt_or_gt_of_ne (fun e => hpq (Fin.ext e)) with hlt | hlt
    · rw [abs_of_neg (by simp [slotPoint]; exact_mod_cast hlt)]
      have : ((p : ℕ) : ℝ) + 1 ≤ (q : ℕ) := by exact_mod_cast hlt
      simp [slotPoint]
      linarith
    · rw [abs_of_pos (by simp [slotPoint]; exact_mod_cast hlt)]
      have : ((q : ℕ) : ℝ) + 1 ≤ (p : ℕ) := by exact_mod_cast hlt
      simp [slotPoint]
      linarith
  -- the box off narrow tubes about the obstacles
  set K₀ : Set V := slotBox (N + 3) ∩ {x | ∀ p ∈ obst, r ≤ ‖shadow x - slotPoint (p : ℕ)‖}
    with hK₀
  set K : Set V := e '' K₀ with hKdef
  have hK₀c : IsCompact K₀ := (isCompact_slotBox _).inter_right (by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun p => isClosed_iInter fun _ => isClosed_le continuous_const
      (PlaneMotion.contDiff_shadow.continuous.sub continuous_const).norm)
  have hK : IsCompact K := hK₀c.image he.2.1.continuous
  have hKO : K ⊆ slabDomain n h := by
    rintro _ ⟨x, ⟨hx, hfr⟩, rfl⟩
    obtain ⟨h2, hf, -⟩ := hbox x (slotBox_subset_slotMargin hx)
    refine ⟨h2, fun hl => ?_⟩
    obtain ⟨p, hp, h0, h1⟩ := hf.1 hl
    have := hfr p hp
    rw [(hshadow x p).2 ⟨h0, h1⟩, sub_self, norm_zero] at this
    linarith
  have hKmem : ∀ x, e x ∈ K ↔ x ∈ K₀ := fun x => heinj.mem_set_image
  obtain ⟨P, hPiso, hPK, hPout, hPtime⟩ := hG.exists_pullback hK hKO
  set Γ := P σ with hΓ
  have hΓimage : ∀ x ∈ K₀, e x ∈ Γ.image ↔ e x ∈ σ.image := fun x hx => by
    simp only [SlabTangle.image, mem_iUnion]
    exact exists_congr fun i => hPK σ i _ ((hKmem x).2 hx)
  -- other arcs in the tubes straightened near a height
  have hband : ∀ v z, z ∈ Icc (-1 : ℝ) 2 → v.re ∈ Icc (0 : ℝ) ((N : ℝ) + 4) →
      v.im ∈ Icc (-1 : ℝ) 1 → point v z ∈ slotBox (N + 3) := fun v z hz h0 h1 => by
    refine ⟨?_, ?_, ?_⟩
    · simp [point]
      constructor <;> linarith [h0.1, h0.2]
    · simpa [point] using h1
    · simpa [point] using hz
  have htube : ∀ (p : Fin (N + 2)) (v : ℂ), ‖v - slotPoint (p : ℕ)‖ ≤ r →
      v.re ∈ Icc (0 : ℝ) ((N : ℝ) + 4) ∧ v.im ∈ Icc (-1 : ℝ) 1 := fun p v hv => by
    have e0 := abs_le.1 ((Complex.abs_re_le_norm _).trans hv)
    have e1 := abs_le.1 ((Complex.abs_im_le_norm _).trans hv)
    simp [slotPoint] at e0 e1
    have : ((p : ℕ) : ℝ) + 1 ≤ (N : ℝ) + 2 := by exact_mod_cast p.isLt
    have : (0 : ℝ) ≤ (p : ℕ) := Nat.cast_nonneg _
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith
  have hIcc01 : Icc (0 : ℝ) 1 ⊆ Icc (-1 : ℝ) 2 := Icc_subset_Icc (by norm_num) (by norm_num)
  obtain ⟨z₀, η, hη, hwin, Φ, S, hΦ2, hΦout, hS, hΦS⟩ :=
    exists_straight_stuff Γ he obst hr hr2 zero_lt_one le_rfl le_rfl
      (fun p hp v hv z hz => (hbox _ (slotBox_subset_slotMargin
        (hband v z (hIcc01 hz) (htube p v hv).1 (htube p v hv).2))).1)
      (fun p hp z hz hmem => by
        have hl := ((hbox _ (slotBox_subset_slotMargin (hband (slotPoint (p : ℕ)) z (hIcc01 hz)
          (htube p _ (by simp [hr.le])).1 (htube p _ (by simp [hr.le])).2))).2.1).2
            ⟨p, hp, (hshadow _ p).1 (by simp)⟩
        obtain ⟨i, t, ht, e'⟩ := mem_iUnion.1 hmem
        exact Γ.avoids i t ht (e'.symm ▸ hl))
      (fun p hp v hv z hz hmem => by
        have hx := hband v z (hIcc01 hz) (htube p v hv.le).1 (htube p v hv.le).2
        have hK0 : point v z ∈ K₀ := ⟨hx, fun q hq => by
          rw [PlaneMotion.shadow_point]
          rcases eq_or_ne q p with rfl | hqp
          · exact hv.ge
          · have := norm_sub_le_norm_sub_add_norm_sub (slotPoint (q : ℕ)) v (slotPoint (p : ℕ))
            rw [norm_sub_rev _ v] at this
            linarith [hapart hqp]⟩
        obtain ⟨q, hq, e0, e1⟩ :=
          (hbox _ (slotBox_subset_slotMargin hx)).2.2.1 ((hΓimage _ hK0).1 hmem)
        have hvq : v = slotPoint (q : ℕ) := by simpa using (hshadow _ q).2 ⟨e0, e1⟩
        have := hapart (p := q) (q := p) fun e => hq (e ▸ hp)
        rw [← hvq] at this
        linarith [hv.le])
  obtain ⟨M, π, pos, o, hL, hpos, ho, homono, hord, hoobst, hSo⟩ :=
    exists_layout hr (hr2.trans (by norm_num)) hS
  -- the layout stretched to the wide box
  obtain ⟨f, F, hf, hF, hfd, hFm, hFf, hfF, hf0, hfA, hfm⟩ := exists_stretch_tuple (M := M)
    (A := (M : ℝ) + 1) (B := (N : ℝ) + 4) (t := fun m => ((m : ℕ) : ℝ) + 1)
    (w := fun m => ((π m : ℕ) : ℝ) + 1 + o m) (by positivity) (by positivity)
    (fun i j hij => by simpa using hij) hord
    (fun m => ⟨by positivity, by
      have : ((m : ℕ) : ℝ) + 1 ≤ M := by exact_mod_cast m.isLt
      linarith⟩)
    (fun m => ⟨by linarith [(ho m).1,
        (Nat.cast_nonneg (π m : ℕ) : (0 : ℝ) ≤ _)], by
      have : ((π m : ℕ) : ℝ) + 1 ≤ (N : ℝ) + 2 := by exact_mod_cast (π m).isLt
      linarith [(ho m).2]⟩)
  have hfmono : StrictMono f := strictMono_of_deriv_pos hfd
  have hFmap : MapsTo F (Icc 0 ((N : ℝ) + 4)) (Icc 0 ((M : ℝ) + 1)) := fun x hx => by
    constructor
    · exact (hFf 0).ge.trans ((congrArg F hf0).le.trans (hFm.monotone hx.1))
    · exact (hFm.monotone hx.2).trans ((congrArg F hfA).ge.trans (hFf _).le)
  set W : ℝ → ℝ := fun z => z₀ + 2 * η / 3 * (z - 1 / 2) with hW
  have hWs : ContDiff ℝ ∞ W :=
    contDiff_const.add (contDiff_const.mul (contDiff_id.sub contDiff_const))
  have hWd : ∀ x, 0 < deriv W x := fun x => by
    rw [show deriv W x = 2 * η / 3 * 1 from
      (((hasDerivAt_id' x).sub_const (1 / 2 : ℝ)).const_mul (2 * η / 3) |>.const_add z₀).deriv]
    linarith
  have hWinj : Injective W := (strictMono_of_deriv_pos hWd).injective
  have hWm : ∀ z ∈ Icc (-1 : ℝ) 2, W z ∈ Icc (z₀ - η) (z₀ + η) := fun z hz => by
    constructor <;> simp only [W] <;> nlinarith [hz.1, hz.2]
  have hW01 : ∀ z ∈ Icc (-1 : ℝ) 2, W z ∈ Icc (-1 : ℝ) 2 := fun z hz =>
    hIcc01 (Ioo_subset_Icc_self (hwin (hWm z hz)))
  -- the move inserted at the heights of the window
  obtain ⟨δu, hδu, hiso⟩ : ∃ δu, IsInserted (e ∘ BraidWord.coordMap id W) obst X σ δu ∧
      δ₁.IsIsotopic δu := by
    set c : ℝ → ℝ := fun u => 1 / 2 + smoothTransition u * (z₀ - 1 / 2)
    set k : ℝ → ℝ := fun u => 1 + smoothTransition u * (2 * η / 3 - 1)
    have h01 : z₀ - η ∈ Ioo (0 : ℝ) 1 ∧ z₀ + η ∈ Ioo (0 : ℝ) 1 :=
      ⟨hwin ⟨le_rfl, by linarith⟩, hwin ⟨by linarith, le_rfl⟩⟩
    have hk : ∀ u, 0 < k u ∧ -1 ≤ c u - 3 / 2 * k u ∧ c u + 3 / 2 * k u ≤ 2 ∧
        -2 ≤ c u - 5 / 2 * k u ∧ c u + 5 / 2 * k u ≤ 3 := fun u => by
      have h0 := smoothTransition.nonneg u
      have h1 := smoothTransition.le_one u
      obtain ⟨⟨a1, a2⟩, b1, b2⟩ := h01
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp only [c, k] <;> nlinarith
    let E : ℝ → V → V := fun u x => e !₂[x 0, x 1, c u + k u * (x 2 - 1 / 2)]
    have hEeq : ∀ u, E u = e ∘ BraidWord.coordMap id (fun z => c u + k u * (z - 1 / 2)) :=
      fun u => by funext x; simp [E, BraidWord.coordMap]
    have hmaps : ∀ u, MapsTo (fun x : V => (!₂[x 0, x 1, c u + k u * (x 2 - 1 / 2)] : V))
        (slotMargin (N + 2)) (slotMargin (N + 2)) := fun u x hx => by
      obtain ⟨hk0, -, -, hl, hu⟩ := hk u
      refine ⟨by simpa using hx.1, by simpa using hx.2.1, ?_, ?_⟩ <;> simp
      · nlinarith [mul_lt_mul_of_pos_left hx.2.2.1 hk0]
      · nlinarith [mul_lt_mul_of_pos_left hx.2.2.2 hk0]
    have hEc : ∀ u, CrossesStraight (E u) obst σ := fun u =>
      ⟨fun x hx => hcs.mem_slab _ (hmaps u hx),
        fun x hx => by simpa [E] using hcs.lines _ (hmaps u hx),
        fun x hx => by simpa [E] using hcs.slots _ (hmaps u hx)⟩
    obtain ⟨ε, hε, hεm⟩ := (hcs.crosses he).exists_margin
    have hcs' : ContDiff ℝ ∞ c :=
      contDiff_const.add (smoothTransition.contDiff.mul contDiff_const)
    have hks' : ContDiff ℝ ∞ k :=
      contDiff_const.add (smoothTransition.contDiff.mul contDiff_const)
    obtain ⟨D, hDs, hDe, hD⟩ := exists_insertion_family (e := E) (Ψ := fun _ => σ)
      (he.2.1.contDiff.comp (contDiff_euclidean.2 fun i => by fin_cases i <;> simp <;> fun_prop))
      (fun u => hEeq u ▸ isPositiveEmbedding_comp_coordMap he contDiff_id
        (contDiff_const.add (contDiff_const.mul (contDiff_id.sub contDiff_const)))
        (fun x => by simp) fun x => by
          rw [(((hasDerivAt_id' x).sub_const (1 / 2 : ℝ)).const_mul (k u) |>.const_add (c u)).deriv]
          simpa using (hk u).1)
      (fun i => (σ.smooth i).comp contDiff_snd) hε
      (fun u i t ht => ⟨(hεm i t ht).1, fun ⟨x, hx, hxe⟩ => (hεm i t ht).2 ⟨_, ⟨by
          simpa using hx.1, by simpa using hx.2.1, by
          obtain ⟨hk0, hl, hu, -, -⟩ := hk u
          constructor <;> simp
          · nlinarith [mul_le_mul_of_nonneg_left hx.2.2.1 hk0.le]
          · nlinarith [mul_le_mul_of_nonneg_left hx.2.2.2 hk0.le]⟩, hxe⟩⟩)
      hEc hb hX
    have hE0 : E 0 = e := by
      funext x
      simp only [E, c, k, smoothTransition.zero, zero_mul, add_zero, one_mul, add_sub_cancel]
      congr 1
      ext i
      fin_cases i <;> simp
    have hE1 : E 1 = e ∘ BraidWord.coordMap id W := by
      rw [hEeq]
      congr 2
      funext z
      simp [c, k, W, smoothTransition.one]
    refine ⟨D 1, hE1 ▸ hD 1, .trans _ (D 0) _ (IsInserted.isIsotopic hb hX hδ₁ (hE0 ▸ hD 0))
      (.rel _ _ ⟨D, hDs, ⟨ε, hε, hDe⟩, fun i t _ => ⟨rfl, rfl⟩⟩)⟩
  -- what the tangles are off and in the box
  obtain ⟨-, -, -, hσu, hδuimg, hδuout⟩ := id hδu
  have hsame : ∀ i y, y ∉ (e ∘ BraidWord.coordMap id W) '' slotBox (N + 2) →
      (y ∈ δu.toFun i '' Icc 0 1 ↔ y ∈ σ.toFun i '' Icc 0 1) := fun i y hy =>
    ⟨fun hm => ((hδuout i).ge ⟨hm, hy⟩).1, fun hm => ((hδuout i).le ⟨hm, hy⟩).1⟩
  have hsub : ∀ {γ : SlabTangle n h} {i : Fin n} {y : V}, y ∈ γ.toFun i '' Icc 0 1 → y ∈ γ.image :=
    fun {γ i y} hy => mem_iUnion.2 ⟨i, hy⟩
  have htrack : ∀ x ∈ slotBox (N + 2), (e ∘ BraidWord.coordMap id W) x ∈ δu.image →
      ∃ p ∉ obst, shadow x = a (slotPoint (p : ℕ)) (x 2) := fun x hx hm => by
    obtain ⟨x', hx', e'⟩ := hδuimg.subset ⟨hm, _, hx, rfl⟩
    obtain ⟨p, hp, hx'⟩ := mem_iUnion₂.1 hx'
    rw [hXa] at hx'
    obtain ⟨z, -, rfl⟩ := hx'
    obtain rfl := (heinj.comp (BraidWord.coordMap_injective injective_id hWinj)) e'
    exact ⟨p, hp, by simp⟩
  have hdiff : ∀ i, ∀ y ∉ K, y ∈ δu.toFun i '' Icc 0 1 ↔ y ∈ σ.toFun i '' Icc 0 1 := by
    intro i y hy
    by_cases hbox' : y ∈ (e ∘ BraidWord.coordMap id W) '' slotBox (N + 2)
    · obtain ⟨x, hx, rfl⟩ := hbox'
      have hnot : BraidWord.coordMap id W x ∉ K₀ := fun hm => hy ((hKmem _).2 hm)
      have hxb : BraidWord.coordMap id W x ∈ slotBox (N + 3) := by
        obtain ⟨⟨h0, h0'⟩, h1, h2⟩ := hx
        exact ⟨⟨by simpa [BraidWord.coordMap] using h0, by
          simp [BraidWord.coordMap]; push_cast at h0'; linarith⟩,
          by simpa [BraidWord.coordMap] using h1, by simpa [BraidWord.coordMap] using hW01 _ h2⟩
      have hsh : shadow (BraidWord.coordMap id W x) = shadow x := by
        simp [shadow, BraidWord.coordMap]
      obtain ⟨q, hq, hlt⟩ : ∃ q ∈ obst, ‖shadow x - slotPoint (q : ℕ)‖ < r := by
        by_contra hn
        push Not at hn
        exact hnot ⟨hxb, fun q hq => by rw [hsh]; exact hn q hq⟩
      constructor <;> intro hm <;> exfalso
      · obtain ⟨p, hp, e'⟩ := htrack x hx (hsub hm)
        linarith [e' ▸ hlt, hfar p hp q hq (x 2)]
      · obtain ⟨p, hp, h0, h1⟩ := (hbox _ (slotBox_subset_slotMargin hxb)).2.2.1 (hsub hm)
        rw [← hsh, (hshadow _ p).2 ⟨h0, h1⟩] at hlt
        linarith [hapart (p := p) (q := q) fun e' => hp (e' ▸ hq)]
    · exact hsame i y hbox'
  -- the chart: stretched slots, straightened stuff
  set J : V → V := BraidWord.coordMap f W with hJ
  have hJinj : Injective J := BraidWord.coordMap_injective hfmono.injective hWinj
  set e' : V → V := e ∘ Φ ∘ J with he'
  have he'pos : Skein.IsPositiveEmbedding (standardOrientation 3) e' := by
    refine isPositiveEmbedding_comp_coordMap (e := e ∘ Φ) ?_ hf hWs hfd hWd
    refine isPositiveEmbedding_comp_of_eventually he Φ (y₀ := (!₂[-1, 0, 0] : V)) ?_
    filter_upwards [(isOpen_Iio.preimage (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0)).mem_nhds
      (show ((!₂[-1, 0, 0] : V) 0) ∈ Iio (0 : ℝ) by simp)] with y hy
    refine hΦout y fun p _ => Or.inr ?_
    refine le_trans ?_ (Complex.abs_re_le_norm _)
    rw [abs_of_neg (by simp [shadow, slotPoint]; linarith [show y 0 < 0 from hy,
      (Nat.cast_nonneg (p : ℕ) : (0 : ℝ) ≤ _)])]
    simp [shadow, slotPoint]
    linarith [show y 0 < 0 from hy, (Nat.cast_nonneg (p : ℕ) : (0 : ℝ) ≤ _)]
  have hJbox : ∀ x ∈ slotBox M, J x ∈ slotBox (N + 3) ∧ W (x 2) ∈ Icc (z₀ - η) (z₀ + η) := by
    rintro x ⟨⟨h0, h0'⟩, h1, h2⟩
    refine ⟨⟨⟨?_, ?_⟩, by simpa [J, BraidWord.coordMap] using h1,
      by simpa [J, BraidWord.coordMap] using hW01 _ h2⟩, hWm _ h2⟩
    · simpa [J, BraidWord.coordMap, hf0] using hfmono.monotone h0
    · have := hfmono.monotone h0'
      rw [hfA] at this
      simp [J, BraidWord.coordMap]
      linarith
  -- points of the layout
  set T : Fin M → ℝ → ℂ := fun m z =>
    ⟨F ((a (slotPoint (π m : ℕ)) z).re + o m), (a (slotPoint (π m : ℕ)) z).im⟩ with hT
  have hTmem : ∀ m, ∀ z ∈ Icc (-1 : ℝ) 2, point (T m z) z ∈ slotBox M := fun m z hz => by
    obtain ⟨⟨h0, h0'⟩, h1⟩ := hint _ ⟨π m, rfl⟩ z
    push_cast at h0'
    refine ⟨?_, by simpa [point, T] using h1, by simpa [point] using hz⟩
    simpa [point, T] using hFmap ⟨by linarith [(ho m).1], by linarith [(ho m).2]⟩
  have huT : ∀ x m, shadow x = T m (x 2) ↔
      shadow (J x) = a (slotPoint (π m : ℕ)) (x 2) + (o m : ℝ) := fun x m => by
    simp only [Complex.ext_iff, T, J, shadow, BraidWord.coordMap]
    simp only [Matrix.cons_val, Complex.add_re, Complex.add_im, Complex.ofReal_re,
      Complex.ofReal_im, add_zero]
    refine and_congr_left fun _ => ⟨fun e => ?_, fun e => ?_⟩
    · rw [e, hfF]
    · rw [← e, hFf]
  have huslot : ∀ x (m : Fin M), shadow x = slotPoint (m : ℕ) ↔
      shadow (J x) = slotPoint (π m : ℕ) + (o m : ℝ) := fun x m => by
    rw [hshadow, hcoord]
    simp only [shadow, J, BraidWord.coordMap]
    simp [← hfm m, hfmono.injective.eq_iff]
  have hO : ∀ m, m ∈ obst.image pos ↔ π m ∈ obst ∧ o m = 0 := fun m => by
    constructor
    · intro hm
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hm
      exact ⟨by rwa [hL.apply_pos], hpos q⟩
    · rintro ⟨hm, h0⟩
      refine Finset.mem_image.2 ⟨π m, hm, ?_⟩
      by_contra hne
      have := homono _ _ (hL.apply_pos _) (lt_of_le_of_ne (hL.pos_le m) hne)
      rw [hpos, h0] at this
      exact this.false
  have hnO : ∀ m, m ∉ obst.image pos → π m ∉ obst ∧ o m = 0 ∨ π m ∈ obst ∧ o m ≠ 0 :=
    fun m hm => by
      by_cases h0 : o m = 0
      · exact Or.inl ⟨fun h' => hm ((hO m).2 ⟨h', h0⟩), h0⟩
      · exact Or.inr ⟨hoobst m h0, h0⟩
  have htubepos : ∀ (p : Fin (N + 2)) (ρ : ℝ), ρ ∈ Ico 0 r →
      ‖slotPoint (p : ℕ) + (ρ : ℂ) - slotPoint (p : ℕ)‖ < r := fun p ρ hρ => by
    rw [add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hρ.1]
    exact hρ.2
  -- what the three sets are in the box
  have key : ∀ x ∈ slotBox M,
      (e' x ∈ fixedLines n h ↔ ∃ m, m ∈ obst.image pos ∧ shadow x = slotPoint (m : ℕ)) ∧
      (e' x ∈ Γ.image ↔ ∃ m, m ∉ obst.image pos ∧ shadow x = slotPoint (m : ℕ)) ∧
      (e' x ∈ (P δu).image ↔ ∃ m, m ∉ obst.image pos ∧ shadow x = T m (x 2)) := by
    intro x hx
    simp only [huslot, huT]
    obtain ⟨hy, hzw⟩ := hJbox x hx
    set y := J x with hydef
    set u := shadow y with hu
    have hy2 : y 2 = W (x 2) := by simp [y, J, BraidWord.coordMap]
    have hpy : point u (W (x 2)) = y := by rw [hu, ← hy2, PlaneMotion.point_shadow]
    have hlines := fun w (hw : w ∈ slotBox (N + 3)) =>
      (hbox w (slotBox_subset_slotMargin hw)).2
    by_cases hc : ∃ q ∈ obst, u = slotPoint (q : ℕ)
    · obtain ⟨q, hq, hcq⟩ := hc
      have hΦy : Φ y = y := hΦout y fun p hp => by
        rcases eq_or_ne p q with rfl | hpq
        · exact Or.inl hcq
        · right
          rw [← hu, hcq]
          linarith [hapart hpq.symm]
      have hfix : e' x ∈ fixedLines n h := by
        show e (Φ y) ∈ _
        rw [hΦy]
        exact (hlines y hy).1.2 ⟨q, hq, (hshadow y q).1 hcq⟩
      have hoff : ∀ γ : SlabTangle n h, e' x ∉ γ.image := fun γ hm => by
        obtain ⟨i, t, ht, e''⟩ := mem_iUnion.1 hm
        exact γ.avoids i t ht (e''.symm ▸ hfix)
      refine ⟨iff_of_true hfix ⟨pos q, Finset.mem_image_of_mem _ hq, ?_⟩,
        iff_of_false (hoff Γ) ?_, iff_of_false (hoff _) ?_⟩
      · rw [hcq, hL.apply_pos, hpos]
        simp
      all_goals
        rintro ⟨m, hm, e''⟩
        rcases hnO m hm with ⟨hn, h0⟩ | ⟨hm', h0⟩
      · rw [h0, Complex.ofReal_zero, add_zero, hcq] at e''
        exact hn (by rwa [← Fin.ext (PlaneMotion.slotPoint_injective e'')])
      · rcases eq_or_ne q (π m) with rfl | hqm
        · rw [hcq] at e''
          simp [h0] at e''
        · have := htubepos (π m) (o m) (ho m)
          rw [← e'', hcq] at this
          linarith [hapart hqm]
      · have := hfar _ hn q hq (x 2)
        rw [h0, Complex.ofReal_zero, add_zero] at e''
        rw [← e'', hcq, sub_self, norm_zero] at this
        linarith
      · rw [hconst _ hm'] at e''
        rcases eq_or_ne q (π m) with rfl | hqm
        · rw [hcq] at e''
          simp [h0] at e''
        · have := htubepos (π m) (o m) (ho m)
          rw [← e'', hcq] at this
          linarith [hapart hqm]
    by_cases ht : ∃ q ∈ obst, ‖u - slotPoint (q : ℕ)‖ < r
    · -- in a tube off its centre
      obtain ⟨q, hq, hlt⟩ := ht
      obtain ⟨q', hq', hlt', hne'⟩ : ∃ q' ∈ obst, ‖shadow (Φ y) - slotPoint (q' : ℕ)‖ < r ∧
          shadow (Φ y) ≠ slotPoint (q' : ℕ) := by
        by_contra hn
        push Not at hn
        have hfix := hΦout (Φ y) fun p hp => by
          rcases lt_or_ge ‖shadow (Φ y) - slotPoint (p : ℕ)‖ r with h' | h'
          exacts [Or.inl (hn p hp h'), Or.inr h']
        have e1 := Φ.injective hfix
        exact hc ⟨q, hq, by rw [hu, ← e1]; exact hn q hq (by rwa [e1])⟩
      have hΦbox : Φ y ∈ slotBox (N + 3) := by
        rw [← PlaneMotion.point_shadow (Φ y), hΦ2, hy2]
        exact hband _ _ (hW01 _ hx.2.2) (htube q' _ hlt'.le).1 (htube q' _ hlt'.le).2
      have hnK : e' x ∉ K := fun hm => not_lt.2 (((hKmem _).1 hm).2 q' hq') hlt'
      have hnfix : e' x ∉ fixedLines n h := fun hm => by
        obtain ⟨p, hp, h0, h1⟩ := (hlines _ hΦbox).1.1 hm
        rw [(hshadow _ p).2 ⟨h0, h1⟩] at hlt' hne'
        rcases eq_or_ne p q' with rfl | hpq
        · exact hne' rfl
        · linarith [hapart hpq]
      have hΓS : e' x ∈ Γ.image ↔ ∃ m, o m ≠ 0 ∧ u = slotPoint (π m : ℕ) + (o m : ℝ) := by
        rw [← hSo, ← hΦS u _ hzw ⟨q, hq, hlt⟩, hpy]
        rfl
      have hΓδ : e' x ∈ (P δu).image ↔ e' x ∈ Γ.image := by
        simp only [SlabTangle.image, mem_iUnion]
        exact exists_congr fun i => hPout δu σ hdiff i _ hnK
      have hnear : ∀ m, π m ∉ obst →
          ∀ w, r ≤ ‖w - slotPoint (q : ℕ)‖ → u ≠ w := fun m hm w hw e'' => by
        rw [← e''] at hw
        linarith
      refine ⟨iff_of_false hnfix ?_, hΓS.trans ⟨?_, ?_⟩, (hΓδ.trans hΓS).trans ⟨?_, ?_⟩⟩
      · rintro ⟨m, hm, e''⟩
        obtain ⟨hm', h0⟩ := (hO m).1 hm
        exact hc ⟨π m, hm', by simpa [h0] using e''⟩
      · rintro ⟨m, h0, e''⟩
        exact ⟨m, fun hm => h0 ((hO m).1 hm).2, e''⟩
      · rintro ⟨m, hm, e''⟩
        refine ⟨m, fun h0 => ?_, e''⟩
        obtain ⟨hn, -⟩ := (hnO m hm).resolve_right fun h' => h'.2 h0
        rw [h0, Complex.ofReal_zero, add_zero] at e''
        exact hnear m hn _ (by linarith [hapart (p := π m) (q := q) fun e3 => hn (e3 ▸ hq)]) e''
      · rintro ⟨m, h0, e''⟩
        exact ⟨m, fun hm => h0 ((hO m).1 hm).2, by rw [hconst _ (hoobst m h0)]; exact e''⟩
      · rintro ⟨m, hm, e''⟩
        have h0 : o m ≠ 0 := fun h0 => by
          obtain ⟨hn, -⟩ := (hnO m hm).resolve_right fun h' => h'.2 h0
          rw [h0, Complex.ofReal_zero, add_zero] at e''
          exact hnear m hn _ (hfar _ hn q hq _) e''
        exact ⟨m, h0, by rwa [hconst _ (hoobst m h0)] at e''⟩
    · -- off the tubes
      push Not at ht
      have hΦy : Φ y = y := hΦout y fun p hp => Or.inr (ht p hp)
      have hyK : y ∈ K₀ := ⟨hy, ht⟩
      have he'y : e' x = e y := by simp [e', y, hΦy]
      have hout' : ∀ m, π m ∈ obst → u ≠ slotPoint (π m : ℕ) + (o m : ℝ) := fun m hm e'' => by
        have := ht _ hm
        rw [e''] at this
        linarith [htubepos (π m) (o m) (ho m)]
      rw [he'y]
      refine ⟨iff_of_false (hKO ((hKmem y).2 hyK)).2 ?_, ?_, ?_⟩
      · rintro ⟨m, hm, e''⟩
        exact hout' m ((hO m).1 hm).1 e''
      · rw [hΓimage y hyK, (hlines y hy).2]
        constructor
        · rintro ⟨p, hp, h0, h1⟩
          refine ⟨pos p, fun hm => hp ?_, ?_⟩
          · simpa [hL.apply_pos] using ((hO _).1 hm).1
          · rw [hu, (hshadow y p).2 ⟨h0, h1⟩, hL.apply_pos, hpos]
            simp
        · rintro ⟨m, hm, e''⟩
          rcases hnO m hm with ⟨hn, h0⟩ | ⟨hm', -⟩
          · exact ⟨π m, hn, (hshadow y _).1 (by simpa [hu, h0] using e'')⟩
          · exact absurd e'' (hout' m hm')
      · have hPim : e y ∈ (P δu).image ↔ e y ∈ δu.image := by
          simp only [SlabTangle.image, mem_iUnion]
          exact exists_congr fun i => hPK δu i _ ((hKmem y).2 hyK)
        rw [hPim]
        set x' : V := point u (x 2) with hx'
        have hwx : BraidWord.coordMap id W x' = y := by
          rw [← hpy]
          ext i
          fin_cases i <;> simp [x', point, BraidWord.coordMap]
        constructor
        · intro hm
          by_cases hb' : x' ∈ slotBox (N + 2)
          · obtain ⟨p, hp, e''⟩ := htrack x' hb' (by rwa [comp_apply, hwx])
            refine ⟨pos p, fun hm' => hp (by simpa [hL.apply_pos] using ((hO _).1 hm').1), ?_⟩
            rw [hL.apply_pos, hpos]
            simpa [x'] using e''
          · exfalso
            have hnb : e y ∉ (e ∘ BraidWord.coordMap id W) '' slotBox (N + 2) := by
              rintro ⟨w, hw, e''⟩
              rw [comp_apply] at e''
              have := BraidWord.coordMap_injective injective_id hWinj
                ((heinj e'').trans hwx.symm)
              exact hb' (this ▸ hw)
            obtain ⟨i, hi⟩ := mem_iUnion.1 hm
            obtain ⟨p, hp, h0, h1⟩ :=
              (hlines y hy).2.1 (hsub ((hsame i _ hnb).1 hi))
            refine hb' ⟨?_, ?_, by simpa [x'] using hx.2.2⟩
            · have : ((p : ℕ) : ℝ) + 1 ≤ (N : ℝ) + 2 := by exact_mod_cast p.isLt
              simp [x', point, u, shadow, h0]
              constructor <;> linarith [(Nat.cast_nonneg (p : ℕ) : (0 : ℝ) ≤ _)]
            · simp [x', point, u, shadow, h1]
        · rintro ⟨m, hm, e''⟩
          rcases hnO m hm with ⟨hn, h0⟩ | ⟨hm', -⟩
          · rw [h0, Complex.ofReal_zero, add_zero] at e''
            have hmem : x' ∈ X (π m) := by
              rw [hXa]
              exact ⟨x 2, hx.2.2, by simp only [x']; rw [← e'']⟩
            have := hδuimg.superset ⟨x', mem_iUnion₂.2 ⟨π m, hn, hmem⟩, rfl⟩
            simpa [hwx] using this.1
          · rw [hconst _ hm'] at e''
            exact absurd e'' (hout' m hm')
  have hins : IsInserted e' (obst.image pos) (fun m => (fun z => point (T m z) z) '' Icc (-1) 2)
      Γ (P δu) := by
    have hslotmem : ∀ (m : Fin M), ∀ z ∈ Icc (-1 : ℝ) 2,
        point (slotPoint (m : ℕ)) z ∈ slotBox M := fun m z hz => by
      rw [PlaneMotion.point_slotPoint]
      exact strand_mem_slotBox _ m hz
    have hslot : ∀ m : Fin M, (fun z => point (slotPoint (m : ℕ)) z) '' Icc (-1) 2 = slot m :=
      fun m => image_congr fun z _ => PlaneMotion.point_slotPoint m z
    refine ⟨he'pos, fun x hx => ?_, ?_, ?_, ?_, fun i => ?_⟩
    · obtain ⟨hy, -⟩ := hJbox x hx
      by_cases hmv : ∀ p ∈ obst, shadow (J x) = slotPoint (p : ℕ) ∨
          r ≤ ‖shadow (J x) - slotPoint (p : ℕ)‖
      · simpa [e', hΦout _ hmv] using (hbox _ (slotBox_subset_slotMargin hy)).1
      · obtain ⟨q, hq, hlt⟩ : ∃ q ∈ obst, ‖shadow (Φ (J x)) - slotPoint (q : ℕ)‖ < r := by
          by_contra hn
          push Not at hn
          have hfix := hΦout (Φ (J x)) fun p hp => Or.inr (hn p hp)
          exact hmv fun p hp => Or.inr (by rw [← Φ.injective hfix]; exact hn p hp)
        refine (hbox _ (slotBox_subset_slotMargin (?_ : Φ (J x) ∈ slotBox (N + 3)))).1
        rw [← PlaneMotion.point_shadow (Φ (J x)), hΦ2]
        exact hband _ _ hy.2.2 (htube q _ hlt.le).1 (htube q _ hlt.le).2
    · simpa only [hslot] using inter_image_box (e := e') (c := fun m => m ∈ obst.image pos)
        (T := fun m _ => slotPoint (m : ℕ)) (fun m _ => hslotmem m) fun x hx => (key x hx).1
    · simpa only [hslot] using inter_image_box (e := e') (c := fun m => m ∉ obst.image pos)
        (T := fun m _ => slotPoint (m : ℕ)) (fun m _ => hslotmem m) fun x hx => (key x hx).2.1
    · exact inter_image_box (fun m _ => hTmem m) fun x hx => (key x hx).2.2
    · refine Subset.antisymm ?_ ?_ <;> rintro y ⟨hy, hnb⟩ <;> refine ⟨?_, hnb⟩
      all_goals
        by_cases hyK : y ∈ K
        swap
        · first
            | exact (hPout δu σ hdiff i y hyK).1 hy
            | exact (hPout δu σ hdiff i y hyK).2 hy
      all_goals
        have hns : y ∉ (e ∘ BraidWord.coordMap id W) '' slotBox (N + 2) := by
          rintro ⟨x, hx, rfl⟩
          have hm := (hKmem _).1 hyK
          have hΦx : Φ (BraidWord.coordMap id W x) = BraidWord.coordMap id W x :=
            hΦout _ fun p hp => Or.inr (hm.2 p hp)
          have hxJ : J (!₂[F (x 0), x 1, x 2] : V) = BraidWord.coordMap id W x := by
            simp [J, BraidWord.coordMap, hfF]
          refine hnb ⟨!₂[F (x 0), x 1, x 2], ⟨?_, by simpa using hx.2.1, by simpa using hx.2.2⟩,
            by simp [e', hxJ, hΦx]⟩
          obtain ⟨⟨h0, h0'⟩, -⟩ := hx
          push_cast at h0'
          simpa using hFmap ⟨h0, by linarith⟩
      · exact (hPK δu i y hyK).2 ((hsame i y hns).2 ((hPK σ i y hyK).1 hy))
      · exact (hPK σ i y hyK).2 ((hsame i y hns).1 ((hPK δu i y hyK).1 hy))
  refine ⟨Γ, P δu, M, π, pos, o, F, e', z₀ - η, z₀ + η, hPiso σ,
    .trans _ _ _ (SlabSide.IsGlue.isIsotopic s hG hiso) (hPiso δu), hL, hpos, ho, homono, hF,
    hFm, hFmap, fun m => by rw [← hfm m, hFf], hins,
    (hIcc01 (Ioo_subset_Icc_self (hwin ⟨le_rfl, by linarith⟩))).1, by linarith,
    (hIcc01 (Ioo_subset_Icc_self (hwin ⟨by linarith, le_rfl⟩))).2,
    fun p z hz => ?_, fun i t ht p hp z hz hσi => ?_⟩
  · have e1 : J (slotLine (pos p) z) = slotLine p (W z) := by
      rw [slotLine_eq, slotLine_eq]
      ext i
      fin_cases i
      · simpa [J, BraidWord.coordMap, hpos, hL.apply_pos] using hfm (pos p)
      · simp [J, BraidWord.coordMap]
      · simp [J, BraidWord.coordMap]
    have e2 : Φ (slotLine p (W z)) = slotLine p (W z) := by
      refine hΦout _ fun q hq => ?_
      have hsh : shadow (slotLine p (W z)) = slotPoint (p : ℕ) :=
        (hshadow _ p).2 (by simp [slotLine_eq])
      rw [hsh]
      rcases eq_or_ne p q with rfl | hpq
      · exact Or.inl rfl
      · exact Or.inr (by linarith [hapart hpq])
    simp only [e', comp_apply, e1, e2]
    congr 2
    simp only [W]
    ring
  · refine hPtime σ i t ht (hσi ▸ (hKmem _).2 ⟨?_, fun q hq => ?_⟩)
    · obtain ⟨⟨h0, h0'⟩, h1, h2⟩ := slotLine_mem_slotBox p hz
      exact ⟨⟨h0, by push_cast at h0' ⊢; linarith⟩, h1, h2⟩
    · rw [(hshadow _ p).2 (by simp [slotLine_eq])]
      linarith [hapart (p := p) (q := q) fun e3 => hp (e3 ▸ hq)]

end Canon.SlabTangle
