/-
Regular levels along moving diagrams, and their straightening, for the locality of skein
categories in Cooke, Excision of skein categories and factorisation homology.
-/
import Canon.Lemmas.RibbonGraph.Surface.Locality.Cut
import Canon.Lemmas.RibbonGraph.Surface.Slicing.Straighten
import Canon.Lemmas.RibbonGraph.Surface.Generic.OfDiagram
import Canon.Lemmas.RibbonGraph.Surface.StackSupport

/-!
# Regular levels along moving diagrams

A regular level of a diagram only depends on the figure, and stays regular for nearby times and
heights along a smooth family of maps; likewise a band of the diagram stays over an open set. A
horizontal motion supported over the surface at heights in `(0, 1)` moves a diagram to an
isomorphic one, and finitely many regular levels become cuts by one such motion.

## Main statements

* `RibbonGraphB.SurfaceDiagram.IsRegularLevel.congr`,
  `RibbonGraphB.SurfaceDiagram.IsRegularLevel.eventually_of_family`,
  `RibbonGraphB.SurfaceDiagram.eventually_band_mem`.
* `RibbonGraphB.SurfaceDiagram.exists_straightening_finset`.
-/

open CategoryTheory MonoidalCategory Set Function Filter Bundle TopologicalSpace
open scoped ContDiff Topology Manifold

universe v u

noncomputable section

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M]
  [IsOrientedAtlas M] {U : Opens M} {A B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C}

namespace SurfaceDiagram

variable (S : SurfaceDiagram U A B)

/-- Regular levels only depend on the figure. -/
theorem IsRegularLevel.congr {S : SurfaceDiagram U A B}
    {A' B' : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C} {T : SurfaceDiagram U A' B'} {t : ℝ}
    (h : S.IsRegularLevel t) (e : T.figure = S.figure) : T.IsRegularLevel t :=
  isRegularLevel_of_isRegularHeight (G := fun q => q) (fun _ _ => mdifferentiableAt_id)
    (e.trans (SurfaceFigure.mapSpace_id _).symm) ((S.isRegularLevel_iff t).1 h)

/-- A family of maps that starts at the identity keeps the levels near a regular level regular,
for nearby times. -/
theorem IsRegularLevel.eventually_of_family {G : ℝ → M × ℝ → M × ℝ} {a : ℝ} {V : Set (M × ℝ)}
    (hV : IsOpen V) (hSV : S.support ⊆ V)
    (hG : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)))
      (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ∞ (fun z : ℝ × M × ℝ => G z.1 z.2) (univ ×ˢ V))
    (hGa : ∀ x ∈ V, G a x = x) {h₀ : ℝ} (hr : S.IsRegularLevel h₀) :
    ∀ᶠ p in 𝓝 ((a, h₀) : ℝ × ℝ), ∀ E : SurfaceDiagram U A B,
      E.figure = S.figure.mapSpace (G p.1) → E.IsRegularLevel p.2 := by
  have hms : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, S.strand r s ∈ V := fun r s hs =>
    hSV (Or.inl (mem_iUnion.2 ⟨r, s, hs, rfl⟩))
  have hmp : ∀ c, ∀ q ∈ unitSquare, S.plaque c q ∈ V := fun c q hq =>
    hSV (Or.inr (mem_iUnion.2 ⟨c, q, hq, rfl⟩))
  -- the coupons avoid the heights nearby
  have hpl : ∀ᶠ p in 𝓝 ((a, h₀) : ℝ × ℝ), ∀ c, ∀ q ∈ unitSquare,
      (G p.1 (S.plaque c q)).2 ≠ p.2 := by
    refine eventually_all.2 fun c => ((isCompact_Icc.prod isCompact_Icc : IsCompact unitSquare)
      ).eventually_forall_of_forall_eventually fun q hq => ?_
    have hc : ContinuousAt (fun z : (ℝ × ℝ) × ℝ × ℝ => (G z.1.1 (S.plaque c z.2)).2)
        ((a, h₀), q) := by
      refine continuous_snd.continuousAt.comp (ContinuousAt.comp
        (g := fun z : ℝ × M × ℝ => G z.1 z.2)
        (f := fun z : (ℝ × ℝ) × ℝ × ℝ => (z.1.1, S.plaque c z.2)) ?_ ?_)
      · exact (hG.continuousOn.continuousAt ((isOpen_univ.prod hV).mem_nhds
          ⟨mem_univ _, hmp c q hq⟩))
      · exact ((continuous_fst.comp continuous_fst).prodMk
          ((S.contMDiff_plaque c).continuous.comp continuous_snd)).continuousAt
    have hne : (G a (S.plaque c q)).2 ≠ h₀ := by
      rw [hGa _ (hmp c q hq)]
      exact hr.avoid c q hq
    exact ((hc.sub (g := fun z : (ℝ × ℝ) × ℝ × ℝ => z.1.2)
      (continuous_snd.comp continuous_fst).continuousAt).eventually_ne (sub_ne_zero.2 hne)).mono
        fun z hz e => hz (sub_eq_zero.2 e)
  -- where the images of the ribbons reach the heights nearby their speed is not zero
  have hst : ∀ᶠ p in 𝓝 ((a, h₀) : ℝ × ℝ), ∀ r, ∀ s ∈ Icc (0 : ℝ) 1,
      (G p.1 (S.strand r s)).2 = p.2 →
        deriv (fun y => (G p.1 (S.strand r y)).2) s ≠ 0 := by
    refine eventually_all.2 fun r => isCompact_Icc.eventually_forall_of_forall_eventually
      fun s hs => ?_
    set f : ℝ × ℝ → ℝ := fun z => (G z.1 (S.strand r z.2)).2 with hf
    set Q : Set (ℝ × ℝ) := (fun z => ((z.1, S.strand r z.2) : ℝ × M × ℝ)) ⁻¹' (univ ×ˢ V) with hQ
    have hin : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ))) ∞
        (fun z : ℝ × ℝ => ((z.1, S.strand r z.2) : ℝ × M × ℝ)) :=
      contDiff_fst.contMDiff.prodMk ((S.contMDiff_strand r).comp contDiff_snd.contMDiff)
    have hQo : IsOpen Q := (isOpen_univ.prod hV).preimage hin.continuous
    have hfs : ContDiffOn ℝ ∞ f Q :=
      contMDiffOn_iff_contDiffOn.1 (contMDiff_snd.comp_contMDiffOn
        (hG.comp hin.contMDiffOn fun z hz => hz))
    have haQ : ((a, s) : ℝ × ℝ) ∈ Q := ⟨mem_univ _, hms r s hs⟩
    have hderiv : ∀ z ∈ Q, deriv (fun y => f (z.1, y)) z.2 = fderiv ℝ f z (0, 1) := fun z hz =>
      (((hfs.differentiableOn (by simp)).differentiableAt
        (hQo.mem_nhds hz)).hasFDerivAt.comp_hasDerivAt (f := fun y => (z.1, y)) z.2
          ((hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id z.2))).deriv
    have hπ : Continuous (fun z : (ℝ × ℝ) × ℝ => ((z.1.1, z.2) : ℝ × ℝ)) := by fun_prop
    by_cases h : (S.strand r s).2 = h₀
    · have hne : fderiv ℝ f (a, s) (0, 1) ≠ 0 := by
        rw [← hderiv _ haQ]
        have e : (fun y => f (a, y)) =ᶠ[𝓝 s] fun y => (S.strand r y).2 := by
          filter_upwards [(S.contMDiff_strand r).continuous.continuousAt.preimage_mem_nhds
            (hV.mem_nhds (hms r s hs))] with y hy
          exact congrArg Prod.snd (hGa _ hy)
        rw [e.deriv_eq]
        exact hr.speed_ne r s hs h
      have hd : ContinuousAt (fun z => fderiv ℝ f z (0, 1)) (a, s) :=
        ((hfs.continuousOn_fderiv_of_isOpen hQo (by simp)).clm_apply
          continuousOn_const).continuousAt (hQo.mem_nhds haQ)
      filter_upwards [(hπ.tendsto ((a, h₀), s)).eventually (hQo.mem_nhds haQ),
        (hπ.tendsto ((a, h₀), s)).eventually (hd.eventually_ne hne)] with z hz hz' _
      show deriv (fun y => f (z.1.1, y)) z.2 ≠ 0
      exact (hderiv (z.1.1, z.2) hz).trans_ne hz'
    · have hc : ContinuousAt (fun z : (ℝ × ℝ) × ℝ => f (z.1.1, z.2)) ((a, h₀), s) :=
        ContinuousAt.comp (g := f) (f := fun z : (ℝ × ℝ) × ℝ => (z.1.1, z.2))
          (hfs.continuousOn.continuousAt (hQo.mem_nhds haQ)) hπ.continuousAt
      have hne : f (a, s) ≠ h₀ := by
        rw [hf]
        simp only [hGa _ (hms r s hs)]
        exact h
      filter_upwards [(hc.sub (g := fun z : (ℝ × ℝ) × ℝ => z.1.2)
        (continuous_snd.comp continuous_fst).continuousAt).eventually_ne
          (sub_ne_zero.2 hne)] with z hz e
      exact absurd (sub_eq_zero.2 e) hz
  filter_upwards [hpl, hst] with p hp hp' E hE
  refine isRegularLevel_of_isRegularHeight (fun x hx => ?_) hE ⟨hp, hp'⟩
  exact ((hG.comp (contMDiff_const.prodMk contMDiff_id).contMDiffOn
    fun y hy => ⟨mem_univ p.1, hy⟩).contMDiffAt (hV.mem_nhds (hSV hx))).mdifferentiableAt
      (by simp)

/-- A family of maps that starts at the identity keeps a band over an open set, for nearby times
and bands. -/
theorem eventually_band_mem {G : ℝ → M × ℝ → M × ℝ} {a : ℝ} {V : Set (M × ℝ)}
    (hV : IsOpen V) (hSV : S.support ⊆ V)
    (hG : ContinuousOn (fun z : ℝ × M × ℝ => G z.1 z.2) (univ ×ˢ V))
    (hGa : ∀ x ∈ V, G a x = x) {p₀ q₀ : ℝ} {W : Opens M}
    (hW : ∀ x ∈ S.support, x.2 ∈ Icc p₀ q₀ → x.1 ∈ W) :
    ∀ᶠ z in 𝓝 ((a, p₀, q₀) : ℝ × ℝ × ℝ),
      ∀ x ∈ S.support, (G z.1 x).2 ∈ Icc z.2.1 z.2.2 → (G z.1 x).1 ∈ W := by
  refine S.isCompact_support.eventually_forall_of_forall_eventually fun x hx => ?_
  have hc : ContinuousAt (fun z : (ℝ × ℝ × ℝ) × M × ℝ => G z.1.1 z.2) ((a, p₀, q₀), x) :=
    ContinuousAt.comp (g := fun z : ℝ × M × ℝ => G z.1 z.2)
      (f := fun z : (ℝ × ℝ × ℝ) × M × ℝ => (z.1.1, z.2))
      (hG.continuousAt ((isOpen_univ.prod hV).mem_nhds ⟨mem_univ _, hSV hx⟩))
      (by fun_prop)
  have hx0 : G a x = x := hGa x (hSV hx)
  by_cases h : x.2 ∈ Icc p₀ q₀
  · filter_upwards [(continuous_fst.continuousAt.comp hc).preimage_mem_nhds (W.isOpen.mem_nhds
      (show (G a x).1 ∈ W by rw [hx0]; exact hW x hx h))] with z hz _ using hz
  · set g : (ℝ × ℝ × ℝ) × M × ℝ → ℝ × ℝ × ℝ := fun z => ((G z.1.1 z.2).2, z.1.2) with hg
    have hgc : ContinuousAt g ((a, p₀, q₀), x) :=
      (continuous_snd.continuousAt.comp hc).prodMk
        (continuous_snd.comp continuous_fst).continuousAt
    have ho : IsOpen {y : ℝ × ℝ × ℝ | ¬ (y.2.1 ≤ y.1 ∧ y.1 ≤ y.2.2)} :=
      ((isClosed_le (continuous_fst.comp continuous_snd) continuous_fst).inter
        (isClosed_le continuous_fst (continuous_snd.comp continuous_snd))).isOpen_compl
    filter_upwards [hgc.preimage_mem_nhds (ho.mem_nhds
      (show g ((a, p₀, q₀), x) ∈ _ by simp only [hg, hx0]; exact h))] with z hz hz'
    exact absurd hz' hz

variable [T2Space M] {F : ℝ → M × ℝ → M × ℝ} {K : Set (M × ℝ)}

omit [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [IsOrientedAtlas M] [T2Space M] in
/-- A horizontal motion supported inside keeps the points inside. -/
theorem apply_mem_inside_of_horizontalMotion (hF : IsHorizontalMotion F K)
    (hK : K ⊆ (U : Set M) ×ˢ Ioo (0 : ℝ) 1) (t : ℝ) {x : M × ℝ} (h₁ : x.1 ∈ U)
    (h₂ : x.2 ∈ Ioo (0 : ℝ) 1) : (F t x).1 ∈ U ∧ (F t x).2 ∈ Ioo (0 : ℝ) 1 := by
  by_cases hx : x ∈ K
  · exact hK ((hF.apply_mem_iff t).2 hx)
  · rw [hF.eq_self t x hx]
    exact ⟨h₁, h₂⟩

omit [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [IsOrientedAtlas M] [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C] in
/-- A horizontal motion supported inside fixes a neighbourhood of the bottom and of the top. -/
theorem eventually_eq_self_of_horizontalMotion (hF : IsHorizontalMotion F K)
    (hK : K ⊆ (U : Set M) ×ˢ Ioo (0 : ℝ) 1) (p : M) (top : Bool) :
    ∀ᶠ x in 𝓝 ((p, level top) : M × ℝ), ∀ t, F t x = x :=
  eventually_of_mem (hF.isCompact.isClosed.isOpen_compl.mem_nhds fun h =>
    level_notMem_openUnit top (hK h).2) fun x hx t => hF.eq_self t x hx

/-- A horizontal motion supported inside moves a diagram to an isomorphic one. -/
theorem exists_isomorphic_of_horizontalMotion (hF : IsHorizontalMotion F K)
    (hK : K ⊆ (U : Set M) ×ˢ Ioo (0 : ℝ) 1) :
    ∃ E : SurfaceDiagram U A B, S.SpaceIsotopic E ∧ E.figure = S.figure.mapSpace (F 1) :=
  S.exists_isomorphic_of_motion isOpen_univ (subset_univ _) hF.contMDiff.contMDiffOn
    (fun x _ => hF.zero x) (fun t _ => (hF.injective t).injOn)
    (fun t _ x _ => hF.det3_pos t x)
    (fun t _ c q hq => by rw [hF.spaceMapDeriv_height]; exact S.plaque_upward c q hq)
    (fun t _ x _ h₁ h₂ => apply_mem_inside_of_horizontalMotion hF hK t h₁ h₂)
    fun top a _ => eventually_eq_self_of_horizontalMotion hF hK a.1.proj top

/-- Finitely many regular levels are straightened by one horizontal motion. -/
theorem exists_straightening_finset (L : Finset ℝ) (hL : ∀ l ∈ L, l ∈ Ioo (0 : ℝ) 1)
    (hreg : ∀ l ∈ L, S.IsRegularLevel l) {ε : ℝ} (hε : 0 < ε)
    (hsep : ∀ l ∈ L, ∀ l' ∈ L, l ≠ l' → 2 * ε ≤ |l - l'|) (O : ℝ → Opens M)
    (hO : ∀ l ∈ L, ∀ x ∈ S.support, x.2 = l → x.1 ∈ O l) :
    ∃ (F : ℝ → M × ℝ → M × ℝ) (K : Set (M × ℝ)), IsHorizontalMotion F K ∧
      K ⊆ (⋃ l ∈ L, ((O l ⊓ U : Opens M) : Set M) ×ˢ Ioo (l - ε) (l + ε)) ∧
      K ⊆ (U : Set M) ×ˢ Ioo (0 : ℝ) 1 ∧ (∀ c, ∀ q ∈ unitSquare, S.plaque c q ∉ K) ∧
      ∃ E : SurfaceDiagram U A B, E.figure = S.figure.mapSpace (F 1) ∧
        ∀ l ∈ L, E.IsCut l := by
  choose Fl Kl hFl hKl hKl' hKlp hFls using fun l (hl : l ∈ L) =>
    S.exists_straightening (hreg l hl) (hL l hl) hε (O := O l) fun r s hs h =>
      hO l hl _ (Or.inl (mem_iUnion.2 ⟨r, s, hs, rfl⟩)) h
  have hband : ∀ l ∈ L, ∀ l' ∈ L, l ≠ l' → ∀ h : ℝ, h ∈ Ioo (l - ε) (l + ε) →
      h ∉ Ioo (l' - ε) (l' + ε) := by
    intro l hl l' hl' hne h h1 h2
    have := hsep l hl l' hl' hne
    rcases le_total 0 (l - l') with h3 | h3
    · rw [abs_of_nonneg h3] at this
      linarith [h1.1, h2.2]
    · rw [abs_of_nonpos h3] at this
      linarith [h1.2, h2.1]
  -- the motions of the levels, composed; each one is alone in its band
  have key : ∀ T : Finset ℝ, T ⊆ L → ∃ (F : ℝ → M × ℝ → M × ℝ) (K : Set (M × ℝ)),
      IsHorizontalMotion F K ∧
      K ⊆ (⋃ l ∈ T, ((O l ⊓ U : Opens M) : Set M) ×ˢ Ioo (l - ε) (l + ε)) ∧
      K ⊆ (U : Set M) ×ˢ Ioo (0 : ℝ) 1 ∧ (∀ c, ∀ q ∈ unitSquare, S.plaque c q ∉ K) ∧
      ∀ l, ∀ hl : l ∈ L, l ∈ T → ∀ x : M × ℝ, x.2 ∈ Ioo (l - ε) (l + ε) →
        F 1 x = Fl l hl 1 x := by
    intro T
    induction T using Finset.induction with
    | empty =>
      exact fun _ => ⟨_, ∅, IsHorizontalMotion.refl, empty_subset _, empty_subset _,
        fun _ _ _ => notMem_empty _, fun l _ h => absurd h (Finset.notMem_empty l)⟩
    | insert m T hmT ih =>
      intro hTL
      have hm : m ∈ L := hTL (Finset.mem_insert_self m T)
      have hTL' : T ⊆ L := (Finset.subset_insert m T).trans hTL
      obtain ⟨F, K, hF, hK, hKU, hKp, hFe⟩ := ih hTL'
      refine ⟨fun t y => Fl m hm t (F t y), K ∪ Kl m hm, (hFl m hm).comp hF, ?_,
        union_subset hKU fun z hz => ⟨(hKl m hm hz).1.2, (hKl' m hm hz).2⟩,
        fun c q hq h => h.elim (hKp c q hq) (hKlp m hm c q hq), fun l hl hlT x hx => ?_⟩
      · rw [Finset.set_biUnion_insert]
        exact union_subset (hK.trans subset_union_right)
          ((hKl m hm).trans subset_union_left)
      by_cases e : l = m
      · subst e
        have hxK : x ∉ K := fun h => by
          obtain ⟨l', hl', h'⟩ := mem_iUnion₂.1 (hK h)
          exact hband l hl l' (hTL' hl') (fun e => hmT (e ▸ hl')) _ hx h'.2
        show Fl l hm 1 (F 1 x) = Fl l hl 1 x
        rw [hF.eq_self 1 x hxK]
      · have hlT' : l ∈ T := Finset.mem_of_mem_insert_of_ne hlT e
        have hx' : F 1 x ∉ Kl m hm := fun h =>
          hband l hl m hm e _ hx (hF.snd_eq 1 x ▸ (hKl m hm h).2)
        show Fl m hm 1 (F 1 x) = Fl l hl 1 x
        rw [(hFl m hm).eq_self 1 _ hx', hFe l hl hlT' x hx]
  obtain ⟨F, K, hF, hK, hKU, hKp, hFe⟩ := key L subset_rfl
  set E := S.mapSpace (Θ := F 1) (hF.contMDiff_apply 1) (hF.injective 1).injOn
    (fun x _ h₁ h₂ => apply_mem_inside_of_horizontalMotion hF hKU 1 h₁ h₂)
    (fun top a _ => (eventually_eq_self_of_horizontalMotion hF hKU a.1.proj top).mono
      fun x hx => hx 1)
    (fun x _ => injective_of_det3_pos (spaceMapCLM (F 1) x) (hF.det3_pos 1 x))
    (fun c q _ => hF.det3_pos 1 _)
    (fun c q hq => by rw [hF.spaceMapDeriv_height]; exact S.plaque_upward c q hq) with hE
  refine ⟨F, K, hF, hK, hKU, hKp, E, S.figure_mapSpace _ _ _ _ _ _ _, fun l hl => ?_⟩
  refine (S.isStraightLevel_mapSpace (hreg l hl) hF hKp fun r s hs hsl => ?_).isCut
    (Ioo_subset_Icc_self (hL l hl))
  -- near the level the motion is that of the level alone
  have hev : ∀ᶠ z in 𝓝 (S.strand r s), ∀ᶠ w in 𝓝 z, F 1 w = Fl l hl 1 w := by
    refine eventually_eventually_nhds.2 (eventually_of_mem
      ((isOpen_Ioo.preimage continuous_snd).mem_nhds ?_) fun w hw => hFe l hl hl w hw)
    show (S.strand r s).2 ∈ Ioo (l - ε) (l + ε)
    rw [hsl]
    constructor <;> linarith
  filter_upwards [hFls l hl r s hs hsl, (((S.contMDiff_strand r).continuous.tendsto
    s).eventually hev).filter_mono nhdsWithin_le_nhds] with y hy hy'
  rw [spaceMapDeriv_congr hy', spaceMapDeriv_congr hev.self_of_nhds, hy'.self_of_nhds,
    hev.self_of_nhds.self_of_nhds]
  exact hy

end SurfaceDiagram

end RibbonGraphB

end
