/-
Generalized framed links without arcs as framed links of the thickened punctured surface.
-/
import Canon.Lemmas.Skein.RogerYang.Quantum.KnotPush
import Canon.Lemmas.Skein.Bridge.RibbonRel
import Canon.Lemmas.Skein.ModuleLift
import Canon.Lemmas.Skein.StripSurgeryChart

/-!
# From generalized framed links without arcs to the punctured surface

When the open subset `U` is the complement of the punctures, a generalized framed link that does
not meet the lines over the punctures is a framed link of `U × ℝ`, two of these are isotopic only
if the framed links are, and their crossings give skein relations of `U × ℝ`.

## Main results

* `Skein.RogerYang.exists_pushLink_eq`: a link without ends is a link of `U × ℝ`.
* `Skein.RogerYang.isotopicB_of_mk_pushLink_eq`: so is an isotopy.
* `Skein.RogerYang.mk_eq_of_isCrossingTriple_pushLink`, `mk_eq_of_isTrivialLoopUnion_pushLink`:
  crossings and trivial loops in the skein algebra of `U`.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein.RogerYang

variable {Sbar : Type*} [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
  [IsManifold (𝓡 2) ∞ Sbar] [T2Space Sbar] {V : Set Sbar}
  {U : TopologicalSpace.Opens Sbar}

variable (U) in
/-- The open subset over `U` of the thickened surface. -/
def thickenedOpens : TopologicalSpace.Opens (Sbar × ℝ) :=
  ⟨(U : Set Sbar) ×ˢ univ, U.isOpen.prod isOpen_univ⟩

/-- A point over `U` as a point of the thickened open subset. -/
def pullPt (w : thickenedOpens U) : U × ℝ :=
  (⟨w.1.1, w.2.1⟩, w.1.2)

omit [IsManifold (𝓡 2) ∞ Sbar] [T2Space Sbar] in
theorem contMDiff_pullPt :
    ContMDiff ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ (pullPt (U := U)) :=
  ((ContMDiff.subtypeVal_comp_iff U _).1 (contMDiff_fst.comp contMDiff_subtype_val)).prodMk
    (contMDiff_snd.comp contMDiff_subtype_val)

omit [IsManifold (𝓡 2) ∞ Sbar] [T2Space Sbar] in
theorem injective_mfderiv_pullPt (w : thickenedOpens U) : Function.Injective
    (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) (pullPt (U := U)) w) := by
  have h := mfderiv_comp w ((contMDiff_pushPt (U := U)).mdifferentiableAt (by simp))
    ((contMDiff_pullPt (U := U)).mdifferentiableAt (by simp))
  rw [show pushPt ∘ pullPt (U := U) = (Subtype.val : thickenedOpens U → Sbar × ℝ) from rfl,
    Manifold.mfderiv_opens_subtype_val] at h
  intro a b e
  exact (DFunLike.congr_fun h a).trans ((congrArg _ e).trans (DFunLike.congr_fun h b).symm)

omit [T2Space Sbar] in
/-- A map into `U × ℝ` preserves orientation where its composite with the inclusion does. -/
theorem preservesAt_of_pushPt (o : Manifold.Orientation (𝓡 2) Sbar)
    {o' : Manifold.Orientation 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))}
    {f : EuclideanSpace ℝ (Fin 3) → U × ℝ} {x : EuclideanSpace ℝ (Fin 3)}
    (hf : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) f x)
    (h : o'.PreservesAt (thickenedOrientation o) (pushPt ∘ f) x) :
    o'.PreservesAt (thickenedOrientation (o.restrictOpens U)) f x := by
  have hd : mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) (pushPt (U := U)) (f x) =
      ContinuousLinearMap.id ℝ _ := by
    refine (mfderiv_prodMap ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero)
      mdifferentiableAt_id).trans ?_
    rw [Manifold.mfderiv_opens_subtype_val, mfderiv_id]
    exact ContinuousLinearMap.ext fun _ => rfl
  have hp := preserves_pushPt o (f x) (U := U)
  rw [Manifold.Orientation.preservesAt_iff_carriesOrientation] at h hp ⊢
  rw [mfderiv_comp x (contMDiff_pushPt.mdifferentiableAt (by simp)) hf, hd] at h
  rw [hd] at hp
  obtain ⟨A, hA, hA'⟩ := h
  obtain ⟨B, hB, hB'⟩ := hp
  obtain rfl : B = LinearEquiv.refl ℝ _ := LinearEquiv.ext hB
  rw [Orientation.map_refl] at hB'
  exact ⟨A, hA, hA'.trans (hB'.symm.trans (Manifold.Orientation.reindex_finCongr_self _ _))⟩

omit [IsManifold (𝓡 2) ∞ Sbar] [T2Space Sbar] in
/-- A family of bands over `U` is a family of bands of `U × ℝ`. -/
theorem exists_bands_pullPt_of_family {n : ℕ} {F : ℝ → Fin n → ℝ × ℝ → Sbar × ℝ}
    (hF : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞
      fun q : ℝ × ℝ × ℝ => F q.1 i q.2)
    (hband : ∀ r ∈ Icc (0 : ℝ) 1, IsBandFamily ((𝓡 2).prod 𝓘(ℝ, ℝ)) (F r))
    (h : ∀ r ∈ Icc (0 : ℝ) 1, ∀ p ∈ bandSet (F r), p.1 ∈ U) :
    ∃ G : ℝ → Fin n → ℝ × ℝ → U × ℝ,
      (∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞
        fun q : ℝ × ℝ × ℝ => G q.1 i q.2) ∧
      (∀ r, IsBandFamily ((𝓡 2).prod 𝓘(ℝ, ℝ)) (G r)) ∧
      (∀ i σ τ, |τ| ≤ 1 → pushPt (G 0 i (σ, τ)) = F 0 i (σ, τ)) ∧
      pushPt '' bandSet (G 0) = bandSet (F 0) ∧ pushPt '' bandSet (G 1) = bandSet (F 1) := by
  obtain ⟨G, hG, hGb, h0, h1⟩ := exists_bands_opens_of_family (U := thickenedOpens U) hF hband
    fun r hr i σ t ht => ⟨h r hr _ ⟨i, σ, t, ht, rfl⟩, mem_univ _⟩
  refine ⟨fun r i q => pullPt (G r i q), fun i => contMDiff_pullPt.comp (hG i), fun r =>
    (hGb r).comp_of_injOn contMDiff_pullPt (fun a _ b _ e => Subtype.ext (congrArg pushPt e))
      (fun w _ => injective_mfderiv_pullPt w) fun _ _ => BoundarylessManifold.isInteriorPoint,
    fun i σ τ hτ => h0 i σ τ hτ, ?_, ?_⟩
  · exact (bandSet_comp _ _).symm.trans (bandSet_congr_of_eqOn_strip fun i σ t ht => h0 i σ t ht)
  · exact (bandSet_comp _ _).symm.trans (bandSet_congr_of_eqOn_strip fun i σ t ht => h1 i σ t ht)

omit [IsManifold (𝓡 2) ∞ Sbar] [T2Space Sbar] in
/-- A parametrised link that meets no line over a puncture has no arc. -/
theorem arcs_eq_zero_of_forall_notMem {n m : ℕ} {c : Fin n → ℝ × ℝ → Sbar × ℝ}
    {a : Fin m → ℝ × ℝ → Sbar × ℝ} (hP : IsLinkParam V c a)
    (h : ∀ p ∈ bandSystemSet c a, p.1 ∉ V) : m = 0 := by
  by_contra hm
  have hr : ((0 : ℝ), (0 : ℝ)) ∈ bandRect := by simp [bandRect]
  let j : Fin m := ⟨0, Nat.pos_of_ne_zero hm⟩
  exact h _ (Or.inr (mem_iUnion.2 ⟨j, mem_image_of_mem _ hr⟩))
    ((hP.2.2.2.2.2.1 j _ hr).2 (Or.inl rfl))

/-- **A link without ends is a framed link of `U × ℝ`.** -/
theorem exists_pushLink_eq (hU : ∀ x : U, x.1 ∉ V) (hU' : ∀ x, x ∉ V → x ∈ U) (L : Link V)
    (hL : ∀ p ∈ L.1, p.1 ∉ V) :
    ∃ K : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (U × ℝ), pushLink hU K = L := by
  obtain ⟨n, m, c, a, hP, e⟩ := L.2
  obtain rfl := arcs_eq_zero_of_forall_notMem hP (e ▸ hL)
  obtain ⟨G, -, hG, -, hG0, -⟩ := exists_bands_pullPt_of_family (U := U) (F := fun _ => c)
    (fun i => (hP.1.1 i).comp (contMDiff_iff_contDiff.2 contDiff_snd)) (fun _ _ => hP.1)
    fun _ _ p hp => hU' _ (hP.2.1 p hp)
  refine ⟨⟨bandSet (G 0), n, _, hG 0, rfl⟩, Subtype.ext ?_⟩
  rw [e, bandSystemSet_fin_zero_right]
  exact hG0

/-- The framed link is determined by its generalized framed link. -/
theorem injective_pushLink (hU : ∀ x : U, x.1 ∉ V) : Function.Injective (pushLink hU) :=
  fun _ _ h => FramedLink.ext (injective_pushPt.image_injective (congrArg Subtype.val h))

/-- **Isotopic links without ends come from isotopic framed links.** -/
theorem isotopicB_of_mk_pushLink_eq (hU : ∀ x : U, x.1 ∉ V) (hU' : ∀ x, x ∉ V → x ∈ U)
    {K K' : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (U × ℝ)}
    (h : LinkClass.mk (pushLink hU K) = LinkClass.mk (pushLink hU K')) : K.IsotopicB K' := by
  suffices key : ∀ L L' : Link V, Relation.EqvGen Link.IsotopicB L L' →
      ((∀ p ∈ L.1, p.1 ∉ V) ↔ ∀ p ∈ L'.1, p.1 ∉ V) ∧
      ∀ K K', pushLink hU K = L → pushLink hU K' = L' → K.IsotopicB K' from
    (key _ _ (Quot.eqvGen_exact h)).2 K K' rfl rfl
  intro L L' hLL
  induction hLL with
  | refl L =>
    refine ⟨Iff.rfl, fun K K' e e' => ?_⟩
    rw [injective_pushLink hU (e.trans e'.symm)]
    exact Relation.EqvGen.refl _
  | symm L L' _ ih =>
    exact ⟨ih.1.symm, fun K K' e e' => Relation.EqvGen.symm _ _ (ih.2 K' K e' e)⟩
  | trans L L' L'' _ _ ih ih' =>
    refine ⟨ih.1.trans ih'.1, fun K K'' e e'' => ?_⟩
    obtain ⟨K', e'⟩ := exists_pushLink_eq hU hU' L' (ih.1.1 (e ▸ fun p ⟨x, _, hx⟩ => hx ▸ hU x.1))
    exact Relation.EqvGen.trans _ _ _ (ih.2 K K' e e') (ih'.2 K' K'' e' e'')
  | rel L L' hr =>
    obtain ⟨n, m, c, a, hdef, hP, e0, e1⟩ := hr
    have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
    have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
    refine ⟨?_, fun K K' e e' => ?_⟩
    · constructor
      · intro hL
        obtain rfl := arcs_eq_zero_of_forall_notMem (hP 0 h0) (e0 ▸ hL)
        rw [e1, bandSystemSet_fin_zero_right]
        exact (hP 1 h1).2.1
      · intro hL
        obtain rfl := arcs_eq_zero_of_forall_notMem (hP 1 h1) (e1 ▸ hL)
        rw [e0, bandSystemSet_fin_zero_right]
        exact (hP 0 h0).2.1
    · obtain rfl := arcs_eq_zero_of_forall_notMem (hP 0 h0)
        (e0 ▸ e ▸ fun p ⟨x, _, hx⟩ => hx ▸ hU x.1)
      obtain ⟨G, hG, hGb, -, hG0, hG1⟩ := exists_bands_pullPt_of_family (U := U) hdef.1
        (fun r hr => (hP r hr).1) fun r hr p hp => hU' _ ((hP r hr).2.1 p hp)
      rw [bandSystemSet_fin_zero_right, ← hG0, ← congrArg Subtype.val e] at e0
      rw [bandSystemSet_fin_zero_right, ← hG1, ← congrArg Subtype.val e'] at e1
      exact Relation.EqvGen.rel _ _ ⟨n, G, hG, fun r _ => hGb r,
        injective_pushPt.image_injective e0, injective_pushPt.image_injective e1⟩

omit [T2Space Sbar] in
/-- An oriented ball that misses the lines over the punctures is one of `U × ℝ`. -/
theorem exists_pullPt_ball (hU' : ∀ x, x ∉ V → x ∈ U) {o : Manifold.Orientation (𝓡 2) Sbar}
    {φ : EuclideanSpace ℝ (Fin 3) → Sbar × ℝ} (hφ : IsOrientedBall (thickenedOrientation o) φ)
    (hV : ∀ p ∈ standardBall, (φ p).1 ∉ V) :
    ∃ ψ : EuclideanSpace ℝ (Fin 3) → U × ℝ,
      IsOrientedBall (thickenedOrientation (o.restrictOpens U)) ψ ∧
      (∀ p ∈ standardBall, pushPt (ψ p) = φ p) ∧
      ∀ S ⊆ standardBall, pushPt '' (ψ '' S) = φ '' S := by
  obtain ⟨φ', ⟨hφs, hφo, hφi⟩, hφe⟩ := hφ.exists_opens (U := thickenedOpens U)
    (by rintro _ ⟨p, hp, rfl⟩; exact ⟨hU' _ (hV p hp), mem_univ _⟩)
  refine ⟨pullPt ∘ φ', ⟨contMDiff_pullPt.comp hφs, fun p => preservesAt_of_pushPt o
      ((contMDiff_pullPt.comp hφs).mdifferentiableAt (by simp))
      (((thickenedOrientation o).restrictOpens_preserves (thickenedOpens U) (φ' p)).comp (hφo p)
        ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero)
        (hφs.mdifferentiableAt (by simp))),
      fun p hp q hq e => hφi hp hq (Subtype.ext (congrArg pushPt e))⟩, hφe, fun S hS => ?_⟩
  rw [← image_comp]
  exact image_congr fun p hp => hφe p (hS hp)

/-- A crossing without ends gives the skein relation of `U × ℝ`. -/
theorem mk_eq_of_isCrossingTriple_pushLink (hU : ∀ x : U, x.1 ∉ V) (hU' : ∀ x, x ∉ V → x ∈ U)
    (o : Manifold.Orientation (𝓡 2) Sbar) (R : Type*) [CommRing R] (A : Rˣ)
    {Kp KA KB : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (U × ℝ)}
    (h : IsCrossingTriple o (pushLink hU Kp) (pushLink hU KA) (pushLink hU KB)) :
    Skein.SkeinModule.mk (thickenedOrientation (o.restrictOpens U)) R A Kp =
      (A : R) • Skein.SkeinModule.mk _ R A KA +
        ((A⁻¹ : Rˣ) : R) • Skein.SkeinModule.mk _ R A KB := by
  obtain ⟨φ, hφ, hV, ⟨n, m, c, a, hP, hK, hov, hun⟩, e1, e2, e3, e4, e5⟩ := h
  obtain rfl := arcs_eq_zero_of_forall_notMem hP (hK ▸ fun p ⟨x, _, hx⟩ => hx ▸ hU x.1)
  obtain ⟨G, -, hG, hGp, hG0, -⟩ := exists_bands_pullPt_of_family (U := U) (F := fun _ => c)
    (fun i => (hP.1.1 i).comp (contMDiff_iff_contDiff.2 contDiff_snd)) (fun _ _ => hP.1)
    fun _ _ p hp => hU' _ (hP.2.1 p hp)
  obtain ⟨ψ, hball, hψ, himg⟩ := exists_pullPt_ball hU' hφ hV
  have hinj := injective_pushPt (U := U)
  have hstrip : ∀ σ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3),
      (∀ q : ℝ × ℝ, q.1 ∈ Icc (-3 : ℝ) 3 → q.2 ∈ Icc (-1 : ℝ) 1 → σ q ∈ standardBall) →
      IsCrossStrip c φ σ → IsCrossStrip (G 0) ψ σ := by
    rintro σ hσ ⟨i, t₀, k, e, hk, he, hb⟩
    refine ⟨i, t₀, k, e, hk, he, fun x hx y hy => hinj ?_⟩
    rw [hGp i _ _ (by rw [abs_mul, he, one_mul]; exact abs_le.2 hy), hb x hx y hy]
    exact (hψ _ (hσ (x, y) hx hy)).symm
  have hhill2 : ∀ x : ℝ, hill x ∈ Icc (-1 : ℝ) 1 := fun x =>
    ⟨le_trans (by norm_num) (Real.smoothTransition.nonneg _), Real.smoothTransition.le_one _⟩
  have hKp : (Kp : Set (U × ℝ)) = bandSystemSet (G 0) (Fin.elim0 : Fin 0 → ℝ × ℝ → U × ℝ) := by
    rw [bandSystemSet_fin_zero_right]
    refine hinj.image_injective (?_ : pushPt '' (Kp : Set (U × ℝ)) = _)
    rw [hG0, ← bandSystemSet_fin_zero_right c a]
    exact hK
  have hinter : ∀ (K : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (U × ℝ)) (P : Set _),
      (pushLink hU K).1 ∩ φ '' standardBall = φ '' (P ∩ standardBall) →
      (K : Set (U × ℝ)) ∩ ψ '' standardBall = ψ '' (P ∩ standardBall) :=
    fun K P e => hinj.image_injective (by
      rw [image_inter hinj, himg _ Subset.rfl, himg _ inter_subset_right]
      exact e)
  have hdiff : ∀ K : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (U × ℝ),
      (pushLink hU Kp).1 \ φ '' standardBall = (pushLink hU K).1 \ φ '' standardBall →
      (Kp : Set (U × ℝ)) \ ψ '' standardBall =
        (K : Set (U × ℝ)) \ ψ '' standardBall :=
    fun K e => hinj.image_injective (by
      rw [image_sdiff hinj, image_sdiff hinj, himg _ Subset.rfl]
      exact e)
  have ht : StatedTangle.IsSkeinTriple (o.restrictOpens U)
      (RibbonCurl.ofLink ((𝓡 2).boundary U) ℤˣ Kp) (RibbonCurl.ofLink ((𝓡 2).boundary U) ℤˣ KA)
      (RibbonCurl.ofLink ((𝓡 2).boundary U) ℤˣ KB) := by
    refine ⟨_, hball, ⟨n, 0, G 0, Fin.elim0, isTangleParam_of_isBandFamily (hG 0) _,
      hKp, ?_, ?_⟩, hinter _ _ e1, hinter _ _ e2, hinter _ _ e3, hdiff _ e4, hdiff _ e5, rfl, rfl⟩
    · refine Or.inl (hstrip _ (fun q hq hs k => ?_) (hov.resolve_right fun ⟨i, _⟩ => i.elim0))
      rw [abs_le]
      fin_cases k <;> simp [overRibbon] <;>
        constructor <;> linarith [hq.1, hq.2, hs.1, hs.2, (hhill2 q.1).1, (hhill2 q.1).2]
    · refine Or.inl (hstrip _ (fun q hq hs k => ?_) (hun.resolve_right fun ⟨i, _⟩ => i.elim0))
      rw [abs_le]
      fin_cases k <;> simp [underRibbon] <;>
        constructor <;> linarith [hq.1, hq.2, hs.1, hs.2, (hhill2 q.1).1, (hhill2 q.1).2]
  obtain ⟨Lp, L0, Li, hL, hp, hA, hB⟩ :=
    ht.exists_isSkeinTriple_of_ofLink (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2))
  rw [← Skein.SkeinModule.mk_eq_of_isotopic _ R A hp,
    ← Skein.SkeinModule.mk_eq_of_isotopic _ R A hA,
    ← Skein.SkeinModule.mk_eq_of_isotopic _ R A hB]
  exact Skein.SkeinModule.mk_skeinTriple _ R A hL

/-- A trivial loop added without ends gives the loop relation of `U × ℝ`. -/
theorem mk_eq_of_isTrivialLoopUnion_pushLink (hU : ∀ x : U, x.1 ∉ V)
    (hU' : ∀ x, x ∉ V → x ∈ U) (o : Manifold.Orientation (𝓡 2) Sbar) (R : Type*) [CommRing R]
    (A : Rˣ) {K K' : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (U × ℝ)}
    (h : IsTrivialLoopUnion o (pushLink hU K) (pushLink hU K')) :
    Skein.SkeinModule.mk (thickenedOrientation (o.restrictOpens U)) R A K' =
      -(((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R)) •
        Skein.SkeinModule.mk _ R A K) := by
  obtain ⟨φ, hφ, hV, hd, hu⟩ := h
  obtain ⟨ψ, hball, -, himg⟩ := exists_pullPt_ball hU' hφ hV
  have hinj := injective_pushPt (U := U)
  have hann : standardAnnulus ⊆ standardBall := by
    rintro p ⟨h2, -, hp⟩ k
    rw [abs_le]
    fin_cases k <;> simp <;> constructor <;>
      nlinarith [sq_nonneg (p 0), sq_nonneg (p 1), sq_nonneg (p 0 - 3), sq_nonneg (p 0 + 3),
        sq_nonneg (p 1 - 3), sq_nonneg (p 1 + 3)]
  refine Skein.SkeinModule.mk_trivialUnion _ R A ⟨ψ, hball, (disjoint_image_iff hinj).1 ?_,
    hinj.image_injective ?_⟩
  · rw [himg _ Subset.rfl]
    exact hd
  · rw [image_union, himg _ hann]
    exact hu

end Skein.RogerYang
