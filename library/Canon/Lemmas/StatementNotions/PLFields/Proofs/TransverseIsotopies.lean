/-
Isotopies that move cuts into general position.
-/
import Canon.Lemmas.StatementNotions.PLFields.Hypersurfaces.Germs
import Canon.Lemmas.StatementNotions.PLFields.Proofs.TransversePerturbations
import Canon.Lemmas.StatementNotions.PLProducts.FibreTransport
import Canon.Lemmas.StatementNotions.PLProducts.Regions

/-!
# Moving cuts into general position by isotopies

A cut that meets a polyhedron only in the interior of the manifold becomes transverse to it after an
isotopy that fixes the boundary.  The isotopy slides the cut along a bicollar, and less and less
towards its ends.

## Main results

* `PLBlob.exists_isIsotopicToId_extension`: isotopies extend by the identity.
* `PLBlob.Gluing.exists_isIsotopicToId_isTransverseAt`: cuts in general position.
-/

open Set Function Filter Topology PLTopology
open scoped Manifold

noncomputable section

namespace PLBlob

open PLProducts FurtherNotions.PinchedProducts

variable {k l : ℕ}

/-- **Isotopies extend by the identity** from an embedded manifold, if they fix the points in the
closure of the complement. -/
theorem exists_isIsotopicToId_extension {P : Manifold l} {M : Manifold k} {i : P → M} (hi : IsPL i)
    (hinj : Injective i) {H : Icc (0 : ℝ) 1 → P.Homeo P}
    (hH : IsPL fun z : (P.carrier ×ˢ Icc (0 : ℝ) 1 : Set _) =>
      (H ⟨z.1.2, z.2.2⟩ ⟨z.1.1, z.2.1⟩ : P.carrier)) (h0 : ∀ y, H 0 y = y)
    (hb : ∀ t y, i y ∈ closure (range i)ᶜ ∨ i y ∈ M.rim → H t y = y) :
    ∃ e : M.Homeo M, IsIsotopicToId e ∧ (∀ y, e (i y) = i (H 1 y)) ∧ ∀ x ∉ range i, e x = x := by
  choose E hE hE' using fun t => exists_homeo_extension hi hinj (H t) fun y hy => hb t y (.inl hy)
  have key {t x} (h : ∀ y, i y = x → H t y = y) : E t x = x := by
    by_cases hx : x ∈ range i
    · obtain ⟨y, rfl⟩ := hx
      rw [hE, h y rfl]
    · exact hE' t x hx
  refine ⟨E 1, ⟨E, ?_, fun x => key fun y _ => h0 y, fun _ => rfl, fun t x hx =>
    key fun y hy => hb t y (.inr (hy ▸ hx))⟩, hE 1, hE' 1⟩
  obtain ⟨φ, hφ⟩ := exists_plHomeo_range hi hinj
  have hA : IsCompact (Subtype.val '' range i) :=
    (isCompact_range hi.continuous).image continuous_subtype_val
  have hB : IsCompact (Subtype.val '' closure (range i)ᶜ : Set (Fin M.ambientDim → ℝ)) :=
    isClosed_closure.isCompact.image continuous_subtype_val
  refine isPL_of_isClosed_union (hA.prod isCompact_Icc).isClosed (hB.prod isCompact_Icc).isClosed
    (prod_mono_left (Subtype.coe_image_subset _ _)) (prod_mono_left (Subtype.coe_image_subset _ _))
    ?_ ((isPL_iff_val fun z => ?_).1
      (hi.comp (hH.comp ((φ.symm.isPL.comp isPL_prod_fst).prodMk isPL_prod_snd))))
    ((isPL_iff_val fun z => ?_).1 isPL_prod_fst)
  · rintro ⟨x, t⟩ ⟨hx, ht⟩
    by_cases h : (⟨x, hx⟩ : M) ∈ range i
    · exact .inl ⟨⟨_, h, rfl⟩, ht⟩
    · exact .inr ⟨⟨_, subset_closure h, rfl⟩, ht⟩
  · obtain ⟨y, hy⟩ := EquivLike.surjective φ ⟨z.1.1, z.2.1⟩
    have hz : (⟨z.1.1, Subtype.coe_image_subset _ _ z.2.1⟩ : M) = i y :=
      Subtype.ext ((congrArg Subtype.val hy).symm.trans (hφ y))
    exact congrArg Subtype.val ((congrArg (fun y => i (H ⟨z.1.2, z.2.2⟩ y))
      (φ.symm_apply_eq.2 hy.symm)).trans ((hE _ y).symm.trans (congrArg (E _) hz.symm)))
  · obtain ⟨x, hx, hxz⟩ := z.2.1
    exact (congrArg Subtype.val (key (x := ⟨z.1.1, Subtype.coe_image_subset _ _ z.2.1⟩)
      fun y hy => hb ⟨z.1.2, z.2.2⟩ y (.inl ((hy.trans (Subtype.ext hxz.symm)) ▸ hx)))).symm

/-- The function on `[0, 2]` that moves the points in the middle up by `a`. -/
def slideUp (a r : ℝ) : ℝ := min (min (2 * r) (r + a)) (r / 2 + 1)

theorem strictMono_slideUp (a : ℝ) : StrictMono (slideUp a) := fun _ _ h =>
  min_lt_min (min_lt_min (by linarith) (by linarith)) (by linarith)

theorem slideUp_mem {a r : ℝ} (ha : 0 ≤ a) (hr : r ∈ Icc (0 : ℝ) 2) : slideUp a r ∈ Icc (0 : ℝ) 2 :=
  ⟨le_min (le_min (by linarith [hr.1]) (by linarith [hr.1])) (by linarith [hr.1]),
    (min_le_right _ _).trans (by linarith [hr.2])⟩

theorem slideUp_zero {a : ℝ} (ha : 0 ≤ a) : slideUp a 0 = 0 := by
  simp [slideUp, ha]

theorem slideUp_two {a : ℝ} (ha : 0 ≤ a) : slideUp a 2 = 2 := by
  rw [slideUp, min_eq_right (le_min (by norm_num) (by linarith))]
  norm_num

theorem slideUp_zero_left {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 2) : slideUp 0 r = r := by
  rw [slideUp, add_zero, min_eq_left ((min_le_right _ _).trans (by linarith [hr.2])),
    min_eq_right (by linarith [hr.1])]

theorem slideUp_of_le {a r : ℝ} (h : a ≤ r) (h' : r + 2 * a ≤ 2) : slideUp a r = r + a := by
  rw [slideUp, min_eq_left ((min_le_right _ _).trans (by linarith)), min_eq_right (by linarith)]

theorem isPLOn_slideUp : IsPLOn (fun z : ℝ × ℝ => slideUp z.2 z.1) univ := by
  have h1 : IsPLOn (fun z : ℝ × ℝ => 2 * z.1) univ :=
    isPLOn_of_isLinearMap ((2 : ℝ) • LinearMap.fst ℝ ℝ ℝ).isLinear _
  have h2 : IsPLOn (fun z : ℝ × ℝ => z.1 + z.2) univ :=
    isPLOn_of_isLinearMap (LinearMap.fst ℝ ℝ ℝ + LinearMap.snd ℝ ℝ ℝ).isLinear _
  have h3 : IsPLOn (fun z : ℝ × ℝ => z.1 / 2) univ :=
    (isPLOn_of_isLinearMap ((2 : ℝ)⁻¹ • LinearMap.fst ℝ ℝ ℝ).isLinear _).congr fun z _ => by
      simp [div_eq_inv_mul]
  exact (h1.min h2).min (h3.add (isPLOn_const _ _))

/-- Homeomorphisms that slide the points of a cylinder, by different amounts over different
points. -/
theorem exists_slides {Y : Manifold k} {ψ : Y → ℝ} (hψ : PL.IsPLMap 𝓘(ℝ, ℝ) ψ) (h0 : ∀ y, 0 ≤ ψ y) :
    ∃ H : Icc (0 : ℝ) 1 → (Y.cylinder (.mk two_pos)).Homeo (Y.cylinder (.mk two_pos)),
      (IsPL fun z : ((Y.cylinder (.mk two_pos)).carrier ×ˢ Icc (0 : ℝ) 1 : Set _) =>
        (H ⟨z.1.2, z.2.2⟩ ⟨z.1.1, z.2.1⟩ : (Y.cylinder (.mk two_pos)).carrier)) ∧
      ∀ t q, Y.cylinderProj _ (H t q) = Y.cylinderProj _ q ∧ (Y.cylinderHeight _ (H t q)).1 =
        slideUp (min t (ψ (Y.cylinderProj _ q))) (Y.cylinderHeight _ q).1 := by
  set Q := Y.cylinder (.mk two_pos)
  let a (t : Icc (0 : ℝ) 1) (q : Q) : ℝ := min t (ψ (Y.cylinderProj _ q))
  have ha (t q) : 0 ≤ a t q := le_min t.2.1 (h0 _)
  let G (t : Icc (0 : ℝ) 1) (q : Q) : Q :=
    Y.slice ⟨slideUp (a t q) (Y.cylinderHeight _ q).1,
      slideUp_mem (ha t q) (Y.cylinderHeight _ q).2⟩ (Y.cylinderProj _ q)
  have hG : IsPL fun z : (Q.carrier ×ˢ Icc (0 : ℝ) 1 : Set _) =>
      (G ⟨z.1.2, z.2.2⟩ ⟨z.1.1, z.2.1⟩ : Q.carrier) := by
    have hp := (Y.isPL_cylinderProj (.mk two_pos)).comp (isPL_prod_fst (Q := Icc (0 : ℝ) 1))
    have ht : PL.IsPLMap 𝓘(ℝ, ℝ) fun z : (Q.carrier ×ˢ Icc (0 : ℝ) 1 : Set _) => z.1.2 :=
      (isPL_iff_val fun _ => rfl).1 (isPL_prod_snd (P := Q.carrier) (Q := Icc (0 : ℝ) 1))
    have hh : PL.IsPLMap 𝓘(ℝ, ℝ) fun z : (Q.carrier ×ˢ Icc (0 : ℝ) 1 : Set _) =>
        (Y.cylinderHeight _ ⟨z.1.1, z.2.1⟩).1 :=
      (isPL_iff_val fun _ => rfl).1 ((Y.isPL_cylinderHeight (.mk two_pos)).comp
        (isPL_prod_fst (Q := Icc (0 : ℝ) 1)))
    have hmin : IsPLOn (fun z : ℝ × ℝ => min z.1 z.2) univ :=
      (isPLOn_of_isLinearMap (LinearMap.fst ℝ ℝ ℝ).isLinear _).min
        (isPLOn_of_isLinearMap (LinearMap.snd ℝ ℝ ℝ).isLinear _)
    have hu : PL.IsPLMap 𝓘(ℝ, ℝ) fun z : (Q.carrier ×ˢ Icc (0 : ℝ) 1 : Set _) =>
        slideUp (a ⟨z.1.2, z.2.2⟩ ⟨z.1.1, z.2.1⟩) (Y.cylinderHeight _ ⟨z.1.1, z.2.1⟩).1 :=
      isPLMap_comp₂ hh (isPLMap_comp₂ ht
        (IsPL.comp (g := fun y => (⟨ψ y, trivial⟩ : (univ : Set ℝ))) hψ hp) hmin) isPLOn_slideUp
    exact isPL_cons (g := fun z => ⟨_, slideUp_mem (ha ⟨z.1.2, z.2.2⟩ ⟨z.1.1, z.2.1⟩)
      (Y.cylinderHeight _ ⟨z.1.1, z.2.1⟩).2⟩) ((isPL_iff_val fun _ => rfl).1 hu) hp fun _ => rfl
  have hbij (t) : Bijective (G t) := by
    refine ⟨fun q r h => ?_, fun q => ?_⟩
    · have h1 : Y.cylinderProj _ q = Y.cylinderProj _ r :=
        (congrArg (Y.cylinderProj (.mk two_pos)) h :)
      have h2 : slideUp (a t q) (Y.cylinderHeight _ q).1 =
          slideUp (a t r) (Y.cylinderHeight _ r).1 :=
        (congrArg (fun q => (Y.cylinderHeight (.mk two_pos) q).1) h :)
      rw [show a t q = a t r from congrArg (fun y => min t.1 (ψ y)) h1] at h2
      exact Manifold.cylinder_ext (Subtype.ext ((strictMono_slideUp _).injective h2)) h1
    · have hc : Continuous (slideUp (a t q)) := by
        unfold slideUp
        fun_prop
      obtain ⟨r, hr, hrq⟩ := intermediate_value_Icc zero_le_two hc.continuousOn
        (show (Y.cylinderHeight _ q).1 ∈ _ by
          rw [slideUp_zero (ha t q), slideUp_two (ha t q)]
          exact (Y.cylinderHeight _ q).2)
      exact ⟨Y.slice ⟨r, hr⟩ (Y.cylinderProj _ q), Manifold.cylinder_ext (Subtype.ext hrq) rfl⟩
  have hGt (t) : IsPL (G t) := hG.comp (isPL_id.prodMk (isPL_const t))
  choose H hH using fun t => exists_homeo_of_bijective (hGt t) (hbij t)
  refine ⟨H, by simpa only [hH] using hG, fun t q => ?_⟩
  rw [hH]
  exact ⟨rfl, rfl⟩

/-- Disjoint closed sets are separated by a piecewise-linear function. -/
theorem exists_isPLMap_pos {Y : Manifold k} {D F : Set Y} (hD : IsClosed D) (hF : IsClosed F)
    (h : Disjoint D F) : ∃ ψ : Y → ℝ, PL.IsPLMap 𝓘(ℝ, ℝ) ψ ∧ (∀ y, 0 ≤ ψ y) ∧ (∀ y ∈ D, 0 < ψ y) ∧
      ∀ y ∈ F, ψ y = 0 := by
  have : CompactSpace Y := isCompact_iff_compactSpace.1 Y.isCompact
  refine hD.isCompact.induction_on (p := fun D => ∃ ψ : Y → ℝ, PL.IsPLMap 𝓘(ℝ, ℝ) ψ ∧
    (∀ y, 0 ≤ ψ y) ∧ (∀ y ∈ D, 0 < ψ y) ∧ ∀ y ∈ F, ψ y = 0) ?_ ?_ ?_ fun y hy => ?_
  · exact ⟨0, isPL_const (Q := univ) ⟨0, trivial⟩, fun _ => le_rfl, fun _ h => h.elim,
      fun _ _ => rfl⟩
  · rintro A B hAB ⟨ψ, h1, h2, h3, h4⟩
    exact ⟨ψ, h1, h2, fun y hy => h3 y (hAB hy), h4⟩
  · rintro A B ⟨ψ, h1, h2, h3, h4⟩ ⟨ψ', h1', h2', h3', h4'⟩
    refine ⟨fun y => ψ y + ψ' y, isPLMap_comp₂ h1 h1' (F := fun z => z.1 + z.2)
      (isPLOn_of_isLinearMap (LinearMap.fst ℝ ℝ ℝ + LinearMap.snd ℝ ℝ ℝ).isLinear _),
      fun y => add_nonneg (h2 y) (h2' y), ?_, fun y hy => by simp [h4 y hy, h4' y hy]⟩
    rintro y (hy | hy)
    exacts [add_pos_of_pos_of_nonneg (h3 y hy) (h2' y), add_pos_of_nonneg_of_pos (h2 y) (h3' y hy)]
  · obtain ⟨T, hT, hTy, hT'⟩ := exists_bump y
      (hF.isOpen_compl.mem_nhds (Set.disjoint_left.1 h hy)) one_pos
    refine ⟨{z | 0 < T z}, mem_nhdsWithin_of_mem_nhds ?_, T, hT, fun z => (hT' z).1, fun _ h => h,
      fun z hz => by_contra fun h => (hT' z).2.2 h hz⟩
    exact (isOpen_lt continuous_const hT.1).mem_nhds hTy

/-- **A cut becomes transverse to a polyhedron by an isotopy** that fixes the boundary, if it meets
the polyhedron only in the interior. -/
theorem Gluing.exists_isIsotopicToId_isTransverseAt {X W : Manifold (k + 1)} (g : Gluing X W)
    {w : Set W} (hw : Geometry.SimplicialComplex.IsCompactPolyhedron (Subtype.val '' w))
    (hr : ∀ y ∈ g.seam.rim, g.proj (X.incl (g.fst y)) ∉ w) :
    ∃ e : W.Homeo W, IsIsotopicToId e ∧ ∀ p ∈ g.cut, e p ∈ w →
      IsTransverseAt W.carrier (Subtype.val '' g.cut) (Subtype.val '' (e ⁻¹' w)) p.1 := by
  obtain ⟨c, hc, hci, hc1, hco, -⟩ := g.exists_bicollar
  let Q : Manifold (k + 1) := g.seam.cylinder (.mk two_pos)
  let π : Q → g.seam := g.seam.cylinderProj (.mk two_pos)
  let η (q : Q) : ℝ := (g.seam.cylinderHeight (.mk two_pos) q).1
  have hπ : Continuous π := (g.seam.isPL_cylinderProj _).continuous
  have hη : Continuous η := continuous_subtype_val.comp (g.seam.isPL_cylinderHeight _).continuous
  have : CompactSpace Q := isCompact_iff_compactSpace.1 Q.isCompact
  have hwc : IsClosed w := by
    have h := (Canon.GluingSpines.isCompact_of_isCompactPolyhedron hw).isClosed.preimage
      (continuous_subtype_val (p := (· ∈ W.carrier)))
    rwa [preimage_image_eq _ Subtype.val_injective] at h
  have hrim : IsClosed g.seam.rim := by
    have h := g.seam.bdry.isCompact.isClosed.preimage
      (continuous_subtype_val (p := (· ∈ g.seam.carrier)))
    rwa [show g.seam.bdry.carrier = Subtype.val '' g.seam.rim from rfl,
      preimage_image_eq _ Subtype.val_injective] at h
  -- a function that is positive where the cut meets the polyhedron, and zero at its ends
  have hcut : IsPL (g.proj ∘ X.incl ∘ g.fst) := g.isPL_proj.comp (X.isPL_incl.comp g.isPL_fst)
  obtain ⟨ψ, hψ, hψ0, hψw, hψr⟩ := exists_isPLMap_pos (hwc.preimage hcut.continuous) hrim
    (Set.disjoint_left.2 fun y hy hy' => hr y hy' hy)
  obtain ⟨δ, hδ, hδw⟩ := (hwc.preimage hc.continuous).isCompact.exists_forall_le' (a := 0)
    (f := fun q => max (ψ (π q)) |η q - 1|) ((hψ.1.comp hπ).max
      (hη.sub continuous_const).abs).continuousOn fun q hq => by
      by_contra! h
      have h1 := abs_nonpos_iff.1 ((le_max_right _ _).trans h)
      have h2 : c q ∈ w := hq
      rw [hc1 q (sub_eq_zero.1 h1)] at h2
      exact ((hψw _ h2).trans_le ((le_max_left _ _).trans h)).false
  -- a regular level
  obtain ⟨T, hT, hT'⟩ := exists_finite_isTransverse_level Q (h := η)
    (isPL_apply_zero (f := g.seam.cylinderHeight (.mk two_pos)) fun _ => rfl) (finite_singleton _)
    (forall_eq.2 (isCompactPolyhedron_preimage hc hci hw))
  obtain ⟨t, ⟨ht, htδ⟩, htT⟩ := (Ioo_infinite (show (1 : ℝ) < min (3 / 2) (1 + δ) by
    rw [lt_min_iff]; constructor <;> linarith)).exists_notMem_finite hT
  rw [lt_min_iff] at htδ
  -- the slide
  have hψ' : PL.IsPLMap 𝓘(ℝ, ℝ) fun y => min (t - 1) (ψ y) :=
    isPLMap_comp₂ hψ hψ (F := fun z => min (t - 1) z.1)
      ((isPLOn_const _ _).min (isPLOn_of_isLinearMap (LinearMap.fst ℝ ℝ ℝ).isLinear _))
  obtain ⟨H, hH, hHq⟩ := exists_slides hψ' fun y => le_min (by linarith) (hψ0 y)
  have hfix {τ q} (h : min τ.1 (min (t - 1) (ψ (π q))) = 0 ∨ η q = 0 ∨ η q = 2) : H τ q = q := by
    refine Manifold.cylinder_ext (Subtype.ext ((hHq τ q).2.trans
      (?_ : slideUp (min τ.1 (min (t - 1) (ψ (π q)))) (η q) = η q))) (hHq τ q).1
    have h0 : 0 ≤ min τ.1 (min (t - 1) (ψ (π q))) := le_min τ.2.1 (le_min (by linarith) (hψ0 _))
    rcases h with h | h | h
    · rw [h]
      exact slideUp_zero_left (g.seam.cylinderHeight _ q).2
    · rw [h, slideUp_zero h0]
    · rw [h, slideUp_two h0]
  have hn {q} (hq : η q ∈ Ioo 0 2) : range c ∈ 𝓝 (c q) :=
    mem_of_superset (hco.mem_nhds ⟨q, hq, rfl⟩) (image_subset_range _ _)
  obtain ⟨E, hE, hEc, -⟩ := exists_isIsotopicToId_extension hc hci hH
    (fun q => hfix (.inl (min_eq_left (le_min (by simp; linarith) (hψ0 _))))) fun τ q hq => by
      by_cases hq' : η q ∈ Ioo 0 2
      · have hq1 := mem_interior_iff_mem_nhds.2 (hn hq')
        refine hfix (.inl ?_)
        have h : q ∈ Q.rim := (Manifold.mem_rim_iff hc.continuous hci (hn hq')).1
          (hq.resolve_left fun h => by rw [closure_compl] at h; exact h hq1)
        have hr : π q ∈ g.seam.rim := by
          rcases (Manifold.mem_range_cylinder_incl _).1 h with ⟨y, rfl⟩ | ⟨y, rfl⟩ | ⟨y, rfl⟩
          · exact (hq'.1.ne rfl).elim
          · exact (hq'.2.ne rfl).elim
          · obtain ⟨z, hz, hzy⟩ := y.2.2
            exact (Subtype.ext hzy : z = π (g.seam.cylinderSide _ y)) ▸ hz
        have h0 : min (t - 1) (ψ (π q)) = 0 := by
          rw [hψr _ hr, min_eq_right (by linarith)]
        rw [h0, min_eq_right τ.2.1]
      · exact hfix (.inr ((eq_endpoints_or_mem_Ioo_of_mem_Icc
          (g.seam.cylinderHeight (.mk two_pos) q).2).imp_right fun h => h.resolve_right hq'))
  refine ⟨E, hE, ?_⟩
  rintro _ ⟨y, rfl⟩ hy
  -- the cut after the slide
  let i : Q → W := E.symm ∘ c
  have hi : IsPL i := E.symm.isPL.comp hc
  have hii : Injective i := (EquivLike.injective E.symm).comp hci
  let v (y : g.seam) : Q := H 1 (g.seam.slice ⟨1, zero_le_one, one_le_two⟩ y)
  have hv (y) : i (v y) = (g.proj ∘ X.incl ∘ g.fst) y :=
    E.symm_apply_eq.2 ((hEc _).symm.trans (congrArg E (hc1 _ rfl)))
  have hvη (y) : η (v y) = 1 + min (t - 1) (ψ y) := by
    have h := min_le_left (t - 1) (ψ y)
    refine (hHq 1 _).2.trans (.trans (?_ : slideUp (min 1 (min (t - 1) (ψ y))) 1 = _)
      (slideUp_of_le (by linarith) (by linarith)))
    rw [min_eq_right (by linarith)]
  have hicut (q : Q) : i q ∈ g.cut ↔ η q = 1 + min (t - 1) (ψ (π q)) := by
    constructor
    · rintro ⟨y', hy'⟩
      obtain rfl := hii ((hv y').trans hy')
      rw [hvη]
      exact congrArg (fun y => 1 + min (t - 1) (ψ y)) (hHq 1 (g.seam.slice _ y')).1.symm
    · intro h
      refine ⟨π q, (hv _).symm.trans (congrArg i ?_)⟩
      exact Manifold.cylinder_ext (Subtype.ext ((hvη _).trans h.symm)) (hHq 1 _).1
  -- near the polyhedron the cut is the regular level
  have hψv : π (v y) = y := (hHq 1 (g.seam.slice _ y)).1
  have hψy : t - 1 < ψ y := by
    have hcv : c (v y) ∈ w := by
      rwa [← E.apply_symm_apply (c (v y)), show E.symm (c (v y)) = _ from hv y]
    have h := hδw _ hcv
    rw [hvη, hψv, add_sub_cancel_left, abs_of_nonneg (le_min (by linarith) (hψ0 y))] at h
    rcases le_max_iff.1 h with h | h
    · linarith
    · linarith [min_le_left (t - 1) (ψ y)]
  have hvt : η (v y) = t := by
    rw [hvη, min_eq_left hψy.le]
    ring
  have hni : range i ∈ 𝓝 (i (v y)) := by
    refine mem_of_superset (E.isPL.continuous.continuousAt.preimage_mem_nhds (t := range c) ?_) ?_
    · rw [show E (i (v y)) = c (v y) from E.apply_symm_apply _]
      exact hn (by rw [hvt]; constructor <;> linarith)
    · rintro x ⟨q, hq⟩
      exact ⟨q, E.symm_apply_eq.2 hq⟩
  have hni' := mem_nhds_subtype_iff_nhdsWithin.1 hni
  obtain ⟨C, D, -, hD, hCD⟩ := exists_isGermIso_embedding hi hii
  rw [← hv]
  refine (IsTransverse.exists_isGermIso (hCD _ hni) (Y' := Subtype.val '' {q | η q = t})
    (𝓢 := {Subtype.val '' (E ⁻¹' w)}) (σ := fun _ => _) (Subtype.coe_image_subset _ _)
    (Subtype.coe_image_subset _ _) (mem_image_of_mem _ (hv y ▸ mem_range_self y)) ?_
    (fun S hS => ?_) (by rw [image_singleton]; exact hT' t htT)).imp
      fun f h => h.imp fun f' h => ⟨h.1, h.2.1, h.2.2 _ rfl⟩
  · have hev : {q | t - 1 < ψ (π q)} ∈ 𝓝 (v y) :=
      (isOpen_lt continuous_const (hψ.1.comp hπ)).mem_nhds
        (show t - 1 < ψ (π (v y)) by rwa [hψv])
    filter_upwards [hni', (hCD _ hni).tendsto.eventually (mem_nhds_subtype_iff_nhdsWithin.1 hev)]
    rintro _ ⟨_, ⟨q, rfl⟩, rfl⟩ ⟨q', hq', h⟩
    obtain rfl := Subtype.ext (h.trans (hD q))
    rw [hD, Subtype.val_injective.mem_set_image, Subtype.val_injective.mem_set_image, hicut,
      min_eq_left (le_of_lt hq'), add_sub_cancel]
    exact Iff.rfl
  · obtain rfl := hS
    filter_upwards [hni']
    rintro _ ⟨_, ⟨q, rfl⟩, rfl⟩
    rw [hD, Subtype.val_injective.mem_set_image, mem_preimage,
      show E (i q) = c q from E.apply_symm_apply _]
    exact ⟨fun h => ⟨q.2, _, h, rfl⟩, fun ⟨_, _, h, h'⟩ => Subtype.ext h' ▸ h⟩

end PLBlob
