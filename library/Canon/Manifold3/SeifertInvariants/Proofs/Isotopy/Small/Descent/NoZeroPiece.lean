/-
Least dividing circles admit no shorter word after an isotopy of the sides.
-/
import Canon.Lemmas.LowDimensionalTopology.SeifertIsotopy.FrameImage
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.CutTimes
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.PartsHom
import Canon.Manifold3.SeifertInvariants.Proofs.Isotopy.Small.Descent.DividingPosition
import Canon.Manifold3.SeifertInvariants.Proofs.Isotopy.Small.Descent.Remap

/-!
# No shorter word under an isotopy of the sides

Let an isotopy of the sides keep the bottom circle. It moves the blocks to others with a framed
dividing circle, which an isotopy of the level puts in essential position against the circle of the
pair. Carried back to the given frame, that circle is cut into pieces none of which is trivial in
the free product of the two part tori, so its value there has at least as many letters as it has
crossings. If the given dividing circle is least, the carried circle thus has no value with fewer
letters than the given one has crossings.

## Main results

* `Manifold3.SeifertIsotopy.LevelBlocks.exists_essential_image`
* `Manifold3.SeifertIsotopy.LevelFrame.crossings_le_length`
* `Manifold3.SeifertIsotopy.LevelBlocks.false_of_short_word`
-/

open Set Function Filter Topology MarkedSurface
open scoped Manifold ContDiff unitInterval Real

noncomputable section

namespace Manifold3.SeifertIsotopy

variable {M : Type} [TopologicalSpace M] {L A A' D F E E' : Set M}

namespace LevelFrame

variable {α β : Fin 3 → ℤ}

/-- **Essential crossings count letters.** A homeomorphism carries the frame to another one, in
which a circle has essential pieces. The circle carried back has at least two cuts, and no value in
the group of the parts with fewer letters. -/
theorem crossings_le_length [T2Space M] (Φ : LevelFrame L A A' D F α β)
    {G : Fin 3 → M → Circle × Circle}
    (hM : ∀ i, i ≠ 0 → ∃ W R, Φ.IsPartMap i W (G i) R)
    {Ψ : ∀ a b : L, Path a b → PartsGroup} (hΨ : VanKampen.IsCocycleOn univ Ψ)
    (hval : ∀ i, i ≠ 0 → ∀ {a b : L} (p : Path a b) (v : ℤ × ℤ),
      Φ.HasPartTurns G i p v → Ψ _ _ p = partLetter i v)
    {f : M ≃ₜ M} (hfL : f '' L = L) (hfA : f '' A = A) (hfA' : f '' A' = A')
    (hess : ∀ Φ' : LevelFrame L A A' (f '' D) (f '' F) α β, Φ'.HasEssentialPieces E)
    {γ e : C(ℝ, L)} (he : ∀ t, f (e t) = γ t) (hper : Periodic γ 1) (hinj : InjOn γ (Ico 0 1))
    (hrange : range γ = Subtype.val ⁻¹' E) (hfin : (f '' F ∩ E ∩ L).Finite)
    (htr : Transverse ∅ (Subtype.val ⁻¹' E : Set L) (Subtype.val ⁻¹' (f '' F)))
    (hne : (f '' F ∩ E ∩ L).Nonempty) :
    ∃ n : ℕ, 2 ≤ n ∧ (f '' F ∩ E ∩ L).encard ≤ n ∧
      ∀ w : List (Fin 3 × (ℤ × ℤ)), IsConj (Ψ _ _ ((Path.segment (0 : ℝ) 1).map e.continuous))
        (w.map fun l => partLetter l.1 l.2).prod → n ≤ w.length := by
  obtain ⟨Φ', hparts⟩ : ∃ Φ' : LevelFrame L A A' (f '' D) (f '' F) α β,
      ∀ i, Φ'.part i = f '' Φ.part i := by
    obtain ⟨G', -, hG'⟩ := Φ.exists_image_parts f
    have h : ∃ G' : LevelFrame (f '' L) (f '' A) (f '' A') (f '' D) (f '' F) α β,
        ∀ i, G'.part i = f '' Φ.part i := ⟨G', hG'⟩
    rwa [hfL, hfA, hfA'] at h
  have hfr : ∀ t : ℝ, γ (Int.fract t) = γ t := fun t => by
    have := hper.sub_int_mul_eq ⌊t⌋ (x := t)
    rwa [mul_one, Int.self_sub_floor] at this
  have hint : ∀ s t, γ s = γ t → ∃ j : ℤ, s - t = j := fun s t h =>
    Int.fract_eq_fract.1 (hinj ⟨Int.fract_nonneg s, Int.fract_lt_one s⟩
      ⟨Int.fract_nonneg t, Int.fract_lt_one t⟩ ((hfr s).trans (h.trans (hfr t).symm)))
  have hshort : ∀ {s t}, γ s = γ t → |s - t| < 1 → s = t := fun {s t} h h1 => by
    obtain ⟨j, hj⟩ := hint s t h
    rw [hj] at h1
    rw [Int.abs_lt_one_iff.1 (by exact_mod_cast h1 : |j| < 1), Int.cast_zero] at hj
    linarith
  have hE : ∀ t, (γ t : M) ∈ E := fun t => hrange.le (mem_range_self t)
  have hperM : Periodic (fun t => (γ t : M)) 1 := fun t => congrArg Subtype.val (hper t)
  -- the cuts at the moved dividing circle
  set S : Set ℝ := {t ∈ Ico (0 : ℝ) 1 | (γ t : M) ∈ f '' F} with hS
  have hinjS : InjOn (fun t => (γ t : M)) S := fun s hs t ht h =>
    hinj hs.1 ht.1 (Subtype.ext h)
  have hfinS : S.Finite := by
    refine Finite.of_finite_image (hfin.subset ?_) hinjS
    rintro _ ⟨t, ht, rfl⟩
    exact ⟨⟨ht.2, hE t⟩, (γ t).2⟩
  have hneS : ∃ t, (γ t : M) ∈ f '' F := by
    obtain ⟨x, ⟨hxF, hxE⟩, hxL⟩ := hne
    obtain ⟨t, ht⟩ := hrange.ge (show (⟨x, hxL⟩ : L) ∈ (Subtype.val ⁻¹' E : Set L) from hxE)
    exact ⟨t, by rw [ht]; exact hxF⟩
  obtain ⟨n, μ, hn, hμ, hμn, -, -, hncard, hμF, hμoff⟩ := exists_cut_times hperM hfinS hneS
  have hcount : (f '' F ∩ E ∩ L).encard ≤ n := by
    refine (encard_le_encard (t := (fun t => (γ t : M)) '' S) ?_).trans ?_
    · rintro x ⟨⟨hxF, hxE⟩, hxL⟩
      obtain ⟨t, ht⟩ := hrange.ge (show (⟨x, hxL⟩ : L) ∈ (Subtype.val ⁻¹' E : Set L) from hxE)
      have hγt : (γ (Int.fract t) : M) = x := by rw [hfr, ht]
      exact ⟨Int.fract t, ⟨⟨Int.fract_nonneg t, Int.fract_lt_one t⟩, hγt.symm ▸ hxF⟩, hγt⟩
    · rw [hinjS.encard_image, ← hfinS.cast_ncard_eq, hncard]
  have hcut : Φ'.IsCutTimes γ n μ := ⟨hn, hμ, hμn, hμF, hμoff⟩
  choose τ₀ hτ₀0 hτ₀ using hcut.exists_piece
  -- the parts alternate
  have hτper : ∀ p, τ₀ (p + n) = τ₀ p := fun p => by
    refine hcut.part_unique (hτ₀0 _) (hτ₀0 p) ⟨hμ p.lt_succ_self,
      (continuous_subtype_val.comp γ.continuous).continuousOn, fun t ht => ?_, hμF p, hμF _,
      hμoff p⟩ (hτ₀ p)
    have := (hτ₀ (p + n)).mapsTo (show t + 1 ∈ Icc _ _ by
      rw [hμn, show p + n + 1 = p + 1 + n by ring, hμn]
      constructor <;> linarith [ht.1, ht.2])
    simp only [hper t] at this
    exact this
  have halt : ∀ p, τ₀ p ≠ τ₀ (p + 1) := fun p => by
    refine Φ'.part_ne_of_crossing γ.continuous (by norm_num : (0 : ℝ) < 1 / 4)
      (fun s hs t ht h => hshort h (abs_lt.2 ⟨by linarith [hs.1, ht.2], by linarith [hs.2, ht.1]⟩))
      hE (hμF (p + 1)) ?_ (hτ₀0 p) (hτ₀0 (p + 1)) ?_ ?_
    · exact htr.1 (γ (μ (p + 1))) ⟨hE _, hμF (p + 1)⟩ (notMem_empty _)
    · filter_upwards [Ioo_mem_nhdsLT (hμ p.lt_succ_self)] with t ht
      exact ((hτ₀ p).mapsTo (Ioo_subset_Icc_self ht)).1
    · filter_upwards [Ioo_mem_nhdsGT (hμ (p + 1).lt_succ_self)] with t ht
      exact ((hτ₀ (p + 1)).mapsTo (Ioo_subset_Icc_self ht)).1
  have hn2 : 2 ≤ n := by
    by_contra h
    obtain rfl : n = 1 := by omega
    exact halt 0 (hτper 0).symm
  -- seen from the frame the pieces are essential
  have hback : ∀ {S : Set M} {x : M}, x ∈ f '' S → f.symm x ∈ S := by
    rintro S _ ⟨y, hy, rfl⟩
    rwa [f.symm_apply_apply]
  have hpre : ∀ {t : ℝ}, f.symm (γ t : M) = (e t : M) := fun {t} => by
    rw [← he, f.symm_apply_apply]
  have hturns : ∀ p, ∃ v : ℤ × ℤ, v ≠ 0 ∧ Φ.HasPartTurns G (τ₀ p)
      ((Path.segment (μ p) (μ (p + 1))).map e.continuous) v := by
    intro p
    obtain ⟨W, R, hG⟩ := hM _ (hτ₀0 p)
    have hab : μ p ≤ μ (p + 1) := (hμ p.lt_succ_self).le
    have hmem : MapsTo (fun t => (e t : M)) (Icc (μ p) (μ (p + 1))) (Φ.part (τ₀ p) ∩ L) :=
      fun t ht => by
        refine ⟨?_, (e t).2⟩
        show (e t : M) ∈ Φ.part (τ₀ p)
        have h := ((hτ₀ p).mapsTo ht).1
        rw [hparts] at h
        rw [← hpre]
        exact hback h
    have hGe := hG.continuousOn.comp
      (continuous_subtype_val.comp e.continuous).continuousOn hmem
    obtain ⟨φ, hφ, h1⟩ := exists_real_lift hab hGe.fst
    obtain ⟨ψ, hψ, h2⟩ := exists_real_lift hab hGe.snd
    have hone : ∀ t ∈ Icc (μ p) (μ (p + 1)), (γ t : M) ∈ f '' F → (e t : M) ∈ F →
        G (τ₀ p) (e t) = 1 := fun t ht _ hF => (hG.eq_one_iff _ (hmem ht)).2 hF
    have hFa : ∀ q, (e (μ q) : M) ∈ F := fun q => by
      rw [← hpre]
      exact hback (hμF q)
    have hGa := hone _ (left_mem_Icc.2 hab) (hμF p) (hFa p)
    have hGb := hone _ (right_mem_Icc.2 hab) (hμF _) (hFa _)
    have ha := h1 _ (left_mem_Icc.2 hab)
    have hb := h1 _ (right_mem_Icc.2 hab)
    have ha' := h2 _ (left_mem_Icc.2 hab)
    have hb' := h2 _ (right_mem_Icc.2 hab)
    simp only [comp_apply, hGa, hGb, Prod.fst_one, Prod.snd_one] at ha hb ha' hb'
    obtain ⟨v₁, hv₁⟩ := exists_int_of_exp_eq (hb.symm.trans ha)
    obtain ⟨v₂, hv₂⟩ := exists_int_of_exp_eq (hb'.symm.trans ha')
    refine ⟨(v₁, v₂), fun hv => ?_, hFa p, hFa _, fun r => ?_, fun r => φ (AffineMap.lineMap
      (μ p) (μ (p + 1)) (r : ℝ)), fun r => ψ (AffineMap.lineMap (μ p) (μ (p + 1)) (r : ℝ)),
      ?_, ?_, by simp [hv₁], by simp [hv₂], fun r => ?_⟩
    · -- no trivial piece
      simp only [Prod.mk_eq_zero] at hv
      have hmapP : MapsTo f.symm (Φ'.part (τ₀ p) ∩ L) (Φ.part (τ₀ p) ∩ L) := fun x hx =>
        ⟨hback (hparts _ ▸ hx.1), hback (hfL.symm ▸ hx.2)⟩
      refine hess Φ' (τ₀ p) (hτ₀0 p) (fun x => G (τ₀ p) (f.symm x))
        (hG.continuousOn.comp f.symm.continuous.continuousOn hmapP) (fun x hx => ?_)
        (fun x hx y hy h => ?_) (eq_univ_of_forall fun z => ?_) (fun x hx => ?_)
        (fun t => (γ t : M)) (μ p) (μ (p + 1)) (hτ₀ p) (hτ₀ p).continuousOn
        (fun s hs t ht h => hshort (Subtype.ext h) (abs_lt.2 ?_)) (fun t _ => hE t)
        (fun t => ⟨φ t, ψ t⟩)
        (Complex.equivRealProdCLM.symm.continuous.comp_continuousOn (hφ.prodMk hψ))
        (fun t ht => ?_) ?_
      · rw [hG.eq_one_iff _ (hmapP hx)]
        exact ⟨fun h => ⟨_, h, f.apply_symm_apply x⟩, hback⟩
      · exact f.symm.injective (hG.injOn ⟨hmapP hx.1, fun h' => hx.2 ⟨_, h', f.apply_symm_apply x⟩⟩
          ⟨hmapP hy.1, fun h' => hy.2 ⟨_, h', f.apply_symm_apply y⟩⟩ h)
      · obtain ⟨y, ⟨hy, hyL⟩, rfl⟩ := hG.image_eq.ge (mem_univ z)
        exact ⟨f y, ⟨hparts _ ▸ mem_image_of_mem f hy, hfL.le (mem_image_of_mem f hyL)⟩,
          congrArg (G (τ₀ p)) (f.symm_apply_apply y)⟩
      · exact hG.fst_eq_one _ ⟨⟨(hmapP ⟨hx.1.1, hx.2⟩).1, hback hx.1.2⟩, (hmapP ⟨hx.1.1, hx.2⟩).2⟩
      · have := hcut.succ_le p
        constructor <;> linarith [hs.1, hs.2, ht.1, ht.2]
      · show G (τ₀ p) (f.symm (γ t : M)) = _
        rw [hpre]
        exact Prod.ext (h1 t ht) (h2 t ht)
      · refine Complex.ext ?_ ?_ <;> simp only
        · rw [hv.1, Int.cast_zero, add_zero] at hv₁
          exact hv₁.symm
        · rw [hv.2, Int.cast_zero, add_zero] at hv₂
          exact hv₂.symm
    · exact (hmem ((convex_Icc _ _).lineMap_mem (left_mem_Icc.2 hab) (right_mem_Icc.2 hab) r.2)).1
    · exact hφ.comp_continuous (AffineMap.lineMap_continuous.comp continuous_subtype_val)
        fun r => (convex_Icc _ _).lineMap_mem (left_mem_Icc.2 hab) (right_mem_Icc.2 hab) r.2
    · exact hψ.comp_continuous (AffineMap.lineMap_continuous.comp continuous_subtype_val)
        fun r => (convex_Icc _ _).lineMap_mem (left_mem_Icc.2 hab) (right_mem_Icc.2 hab) r.2
    · have hr : AffineMap.lineMap (μ p) (μ (p + 1)) (r : ℝ) ∈ Icc (μ p) (μ (p + 1)) :=
        (convex_Icc _ _).lineMap_mem (left_mem_Icc.2 hab) (right_mem_Icc.2 hab) r.2
      exact Prod.ext (h1 _ hr) (h2 _ hr)
  choose v hv0 hv using hturns
  refine ⟨n, hn2, hcount, fun w hw => Φ.cuts_le_length hΨ hval e hn2 μ
    (by simpa using hμn 0)
    (fun t => Subtype.ext (f.injective (by rw [he, he, hper])))
    (fun p => τ₀ (p % n)) (fun p => v (p % n)) (fun p => hτ₀0 _) (fun p => ?_)
    (fun p => by simp) (fun p => by simp) (fun p => hv0 _) (fun p hp => ?_) hw⟩
  · have hmul : ∀ q, τ₀ (q % n) = τ₀ q := fun q => by
      induction q using Nat.strong_induction_on with
      | _ q ih =>
        rcases lt_or_ge q n with h | h
        · rw [Nat.mod_eq_of_lt h]
        · obtain ⟨q', rfl⟩ := Nat.exists_eq_add_of_le' h
          rw [Nat.add_mod_right, hτper, ih q' (by omega)]
    rw [hmul, hmul]
    exact halt p
  · rw [Nat.mod_eq_of_lt hp]
    exact hv p

end LevelFrame

namespace LevelBlocks

variable [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [T2Space M]
  [CompactSpace M] {o : Manifold.Orientation (𝓡 3) M}

/-- **Position of the moved dividing circle.** An isotopy of the sides that keeps the bottom
circle, followed by one of the level that keeps it too, carries the framed discs to framed ones of
the moved blocks in essential position against a disc. -/
theorem exists_essential_image (X : LevelBlocks o L A A') (hE : IsEssentialDiscRel L E)
    (hDF : X.IsFramed D F)
    (hleast : ∀ D₁ F₁, X.IsFramed D₁ F₁ → (D ∩ E ∩ L).encard ≤ (D₁ ∩ E ∩ L).encard)
    {g : M ≃ₜ M} (hg : IsSideIsotopy L A A' g) (hgD : g '' D ∩ L = D ∩ L) :
    ∃ (k : M ≃ₜ M) (H : I → L ≃ₜ L), Continuous (fun q : I × L => H q.1 q.2) ∧
      H 0 = Homeomorph.refl L ∧ (∀ x : L, k x = H 1 x) ∧ k '' L = L ∧ k '' A = A ∧ k '' A' = A' ∧
      (X.remap g hg).IsFramed ((g.trans k) '' D) ((g.trans k) '' F) ∧
      ((g.trans k) '' D ∩ L = D ∩ L) ∧
      ((g.trans k) '' F ∩ E ∩ L).Finite ∧
      Transverse ∅ (Subtype.val ⁻¹' E : Set L) (Subtype.val ⁻¹' ((g.trans k) '' F)) ∧
      (∀ x : L, (x : M) ∈ (g.trans k) '' F → (x : M) ∈ (g.trans k) '' D → (x : M) ∉ E) ∧
      ∀ Φ : LevelFrame L A A' ((g.trans k) '' D) ((g.trans k) '' F) X.α X.β,
        Φ.HasEssentialPieces E := by
  obtain ⟨hfinD, htrD, hnob⟩ := X.position_of_least hE hDF hleast
  set Y := X.remap g hg
  have hgD' : (Subtype.val ⁻¹' (g '' D) : Set L) = Subtype.val ⁻¹' D := by
    rw [Subtype.preimage_coe_eq_preimage_coe_iff, inter_comm, hgD, inter_comm]
  let d : Set L := Subtype.val ⁻¹' (g '' D)
  let Q : Set L → Prop := fun s => ∃ H : I → L ≃ₜ L, Continuous (fun q : I × L => H q.1 q.2) ∧
    H 0 = Homeomorph.refl L ∧ H 1 '' d = d ∧ s = H 1 '' (Subtype.val ⁻¹' (g '' F))
  have hQ₀ : Q (Subtype.val ⁻¹' (g '' F)) :=
    ⟨fun _ => Homeomorph.refl L, continuous_snd, rfl, image_id _, (image_id _).symm⟩
  have hQ : ∀ (s : Set L) (H : I → L ≃ₜ L), Continuous (fun q : I × L => H q.1 q.2) →
      H 0 = Homeomorph.refl L → H 1 '' d = d → Q s → Q (H 1 '' s) := by
    rintro s H hc h0 hd ⟨H', hc', h0', hd', rfl⟩
    refine ⟨fun t => (H' t).trans (H t), hc.comp (continuous_fst.prodMk hc'), ?_, ?_, ?_⟩
    · ext x; simp [h0, h0']
    · show (H 1 ∘ H' 1) '' d = d
      rw [image_comp, hd', hd]
    · show _ = (H 1 ∘ H' 1) '' _
      rw [image_comp]
  obtain ⟨D₂, F₂, -, hD₂, hfin, htr, ⟨H, hc, h0, hHd, hF₂⟩, -, htri, hess⟩ :=
    Y.exists_framed_essential_pieces_of Q hQ₀ hQ hE.1 (hDF.remap hg) (by rwa [hgD'])
      (by rwa [hgD']) (by rwa [hgD'])
  obtain ⟨k, -, hk, hkL, hkA, hkA', hkF⟩ := Y.exists_move H hc h0
  have hfr : Y.IsFramed ((g.trans k) '' D) ((g.trans k) '' F) := by
    rw [show ⇑(g.trans k) = ⇑k ∘ ⇑g from rfl, image_comp, image_comp]
    exact hkF _ _ (hDF.remap hg)
  have hD₃ : (Subtype.val ⁻¹' ((g.trans k) '' D) : Set L) = d := by
    rw [show ⇑(g.trans k) = ⇑k ∘ ⇑g from rfl, image_comp, preimage_image_of_move hk hkL, hHd]
  have hF₃ : (Subtype.val ⁻¹' ((g.trans k) '' F) : Set L) = Subtype.val ⁻¹' F₂ := by
    rw [show ⇑(g.trans k) = ⇑k ∘ ⇑g from rfl, image_comp, preimage_image_of_move hk hkL, hF₂]
  refine ⟨k, H, hc, h0, hk, hkL, hkA, hkA', hfr, ?_, ?_, hF₃ ▸ htr, fun x hxF hxD => ?_,
    hess _ _ hfr hD₃ hF₃⟩
  · rw [inter_comm, inter_comm D, ← Subtype.preimage_coe_eq_preimage_coe_iff, hD₃]
    exact hgD'
  · refine hfin.subset fun x ⟨⟨hxF, hxE⟩, hxL⟩ => ⟨⟨?_, hxE⟩, hxL⟩
    exact hF₃.le (show (⟨x, hxL⟩ : L) ∈ (Subtype.val ⁻¹' ((g.trans k) '' F) : Set L) from hxF)
  · exact htri x (hF₃.le hxF) (hD₂.ge (hD₃.le hxD))

/-- **No shorter word.** The carried circle of a pair has no value with two letters fewer than the
crossings of a least dividing circle. -/
theorem false_of_short_word (X X₀ : LevelBlocks o L A A') (hX : X.IsReady E E')
    (hcores : X.CoresIn X₀) (hE : IsSideDisc L A E) (hDF : X.IsFramed D F)
    (hleast : ∀ D₁ F₁, X.IsFramed D₁ F₁ → (D ∩ E ∩ L).encard ≤ (D₁ ∩ E ∩ L).encard)
    (hminY : ∀ (Y : LevelBlocks o L A A') (D₂ F₂ : Set M), Y.IsReady E E' → Y.CoresIn X₀ →
      Y.IsFramed D₂ F₂ → (D₂ ∩ E ∩ L).encard = (D ∩ E ∩ L).encard →
      (∀ x : L, (x : M) ∈ F₂ → (x : M) ∈ D₂ → (x : M) ∉ E) →
      (F ∩ E ∩ L).encard ≤ (F₂ ∩ E ∩ L).encard)
    (Φ : LevelFrame L A A' D F X.α X.β) {G : Fin 3 → M → Circle × Circle}
    (hM : ∀ i, i ≠ 0 → ∃ W R, Φ.IsPartMap i W (G i) R)
    {Ψ : ∀ a b : L, Path a b → PartsGroup} (hΨ : VanKampen.IsCocycleOn univ Ψ)
    (hval : ∀ i, i ≠ 0 → ∀ {a b : L} (p : Path a b) (v : ℤ × ℤ),
      Φ.HasPartTurns G i p v → Ψ _ _ p = partLetter i v)
    {g : M ≃ₜ M} (hg : IsSideIsotopy L A A' g) (hgD : g '' D ∩ L = D ∩ L)
    {γ : C(ℝ, L)} (hper : Periodic γ 1) (hinj : InjOn γ (Ico 0 1))
    (hrange : range (fun t => (γ t : M)) = E ∩ L) {n : ℕ} {ν : ℕ → ℝ}
    (hν : Φ.IsCutTimes γ n ν) {e : C(ℝ, L)} (he : ∀ t, g (e t) = γ t)
    {w : List (Fin 3 × (ℤ × ℤ))} (hlen : w.length ≤ max (n - 2) 1)
    (hw : IsConj (Ψ _ _ ((Path.segment (0 : ℝ) 1).map e.continuous))
      (w.map fun l => partLetter l.1 l.2).prod) : False := by
  have hrange' : range γ = Subtype.val ⁻¹' E := by
    ext x
    refine ⟨?_, fun hx => ?_⟩
    · rintro ⟨t, rfl⟩
      exact (hrange.le (mem_range_self t)).1
    · obtain ⟨t, ht⟩ := hrange.ge (⟨hx, x.2⟩ : (x : M) ∈ E ∩ L)
      exact ⟨t, Subtype.ext ht⟩
  -- the given crossings
  have hn : (n : ℕ∞) ≤ (F ∩ E ∩ L).encard := by
    have hin : InjOn (fun p => (γ (ν p) : M)) (Set.Iio n) := fun p hp q hq h => by
      refine hν.strictMono.injective ?_
      have hwin : ∀ p < n, ν 0 ≤ ν p ∧ ν p < ν 0 + 1 := fun p hp =>
        ⟨hν.strictMono.monotone p.zero_le, (hν.add_period 0 ▸ hν.strictMono (by omega))⟩
      have hfr : ∀ t : ℝ, γ (Int.fract t) = γ t := fun t => by
        have := hper.sub_int_mul_eq ⌊t⌋ (x := t)
        rwa [mul_one, Int.self_sub_floor] at this
      obtain ⟨j, hj⟩ := Int.fract_eq_fract.1 (hinj ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
        ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
        ((hfr (ν p)).trans ((Subtype.ext h).trans (hfr (ν q)).symm)))
      have hj0 : j = 0 := Int.abs_lt_one_iff.1 (by
        exact_mod_cast (show |(j : ℝ)| < 1 by
          rw [← hj, abs_lt]
          constructor <;> linarith [hwin p hp, hwin q hq]))
      rw [hj0, Int.cast_zero, sub_eq_zero] at hj
      exact hj
    calc (n : ℕ∞) = (Set.Iio n).encard := by
          rw [← Finset.coe_Iio, Set.encard_coe_eq_coe_finsetCard, Nat.card_Iio]
      _ = ((fun p => (γ (ν p) : M)) '' Set.Iio n).encard := hin.encard_image.symm
      _ ≤ _ := encard_le_encard (by
        rintro _ ⟨p, -, rfl⟩
        exact ⟨⟨hν.mem p, (hrange.le (mem_range_self _)).1⟩, (γ (ν p)).2⟩)
  obtain ⟨k, H, hc, h0, hk, hkL, hkA, hkA', hfr, hfD, hfin, htr, htri, hess⟩ :=
    X.exists_essential_image hE.1 hDF hleast hg hgD
  set f := g.trans k with hf
  have hle : (F ∩ E ∩ L).encard ≤ (f '' F ∩ E ∩ L).encard :=
    hminY (X.remap g hg) _ _ (hX.remap hg) (fun z hz => hcores z (X.coresIn_remap hg z hz)) hfr
      (by rw [inter_right_comm, hfD, inter_right_comm]) htri
  have hne : (f '' F ∩ E ∩ L).Nonempty := by
    refine encard_pos.1 (lt_of_lt_of_le ?_ (hn.trans hle))
    exact_mod_cast hν.pos
  -- the circle carried back
  have hfL : f '' L = L := by
    rw [hf, show ⇑(g.trans k) = ⇑k ∘ ⇑g from rfl, image_comp, hg.image_level, hkL]
  have hfA : f '' A = A := by
    rw [hf, show ⇑(g.trans k) = ⇑k ∘ ⇑g from rfl, image_comp, hg.image_bottom, hkA]
  have hfA' : f '' A' = A' := by
    rw [hf, show ⇑(g.trans k) = ⇑k ∘ ⇑g from rfl, image_comp, hg.image_top, hkA']
  have hgsymm : ∀ x : L, g.symm (x : M) ∈ L := fun x => by
    obtain ⟨y, hy, hyx⟩ := hg.image_level.ge x.2
    rwa [← hyx, g.symm_apply_apply]
  let gi : C(L, L) := ⟨fun x => ⟨g.symm x, hgsymm x⟩,
    (g.symm.continuous.comp continuous_subtype_val).subtype_mk _⟩
  let δ : C(ℝ, L) := ((H 1).symm : C(L, L)).comp γ
  let e' : C(ℝ, L) := gi.comp δ
  have he' : ∀ t, f (e' t) = γ t := fun t => by
    show k (g (g.symm (δ t : M))) = γ t
    rw [g.apply_symm_apply, hk]
    exact congrArg Subtype.val ((H 1).apply_symm_apply (γ t))
  obtain ⟨n', hn2, hcount, hlength⟩ :=
    Φ.crossings_le_length hM hΨ hval hfL hfA hfA' hess he' hper hinj hrange' hfin htr hne
  have hhom : Surface.LoopHomotopic e' e := by
    refine ⟨fun q => gi (H (projIcc (0 : ℝ) 1 zero_le_one q.1) (δ q.2)),
      gi.continuous.comp (hc.comp (((continuous_projIcc (h := zero_le_one' ℝ)).comp
        continuous_fst).prodMk (δ.continuous.comp continuous_snd))),
      fun t => by simp [e', projIcc_left, h0],
      fun t => Subtype.ext (g.injective ?_), fun u t => ?_⟩
    · show g (g.symm _) = g _
      rw [g.apply_symm_apply, he]
      simp [δ, projIcc_right]
    · show gi (H _ (δ (t + 1))) = gi (H _ (δ t))
      simp [δ, hper t]
  have hn' : n ≤ n' := by exact_mod_cast (hn.trans hle).trans hcount
  have := hlength w ((hΨ.isConj_of_loopHomotopic hhom).trans hw)
  omega

end LevelBlocks

end Manifold3.SeifertIsotopy

end
