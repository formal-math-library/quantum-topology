/-
An annulus with a coupon coloured by the idempotent of a retract has the value of the annulus
coloured by the retract.
-/
import Canon.DefectTQFT.Proofs.FRS.DrawingLinearity
import Canon.DefectTQFT.Proofs.RT.Recolour.MapColours
import Canon.Lemmas.CGP.RenormalizedGraph
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.Foams.Retract.Presented
import Canon.Lemmas.RibbonGraph.EvalLaws.AnnularFigure
import Canon.Lemmas.RibbonGraph.EvalLaws.ChordPlaces

/-!
# Annuli with a coupon coloured by an idempotent

Let annuli of a closed ribbon diagram be coloured by an object `K`, and let each of them pass
through a coupon coloured by the idempotent of a retract of `K`.  In a modular category the value is
that of the diagram with the annuli coloured by the retracts and without these coupons.

## Main results

* `ReshetikhinTuraev.presentedVal_eq_of_retract`.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB RibbonGraphB.Diagram
open FurtherTheorems.GeneralisedOrbifolds FurtherTheorems.GeneralisedOrbifolds.RetractPair
open DefectTQFT.RT
open LatticeConjectures.Skein (IsStrictOnObjects mapSpaceFigure)

noncomputable section

universe v u v' u' w

namespace ReshetikhinTuraev

section Colours

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {V : Type u'} [Category.{v'} V] [MonoidalCategory V] [RightRigidCategory V] {F : C ⥤ V}
  {ι : Type w} {s : ι → ℝ × ℝ → ℝ × ℝ × ℝ} {x : ι → Bool → ℝ} {X : ι → C}
  {A B : Boundary C} {A' B' : Boundary V}

omit [MonoidalCategory C] [RightRigidCategory C] [MonoidalCategory V] [RightRigidCategory V] in
/-- Carrying colours along a functor commutes with putting coupons on squares. -/
theorem mapSpaceFigure_vertices (F : C ⥤ V) (T : Figure C) (f : ι → Arrow C) (S : Set ι) :
    mapSpaceFigure F (T.vertices s x f S) =
      (mapSpaceFigure F T).vertices s x (fun j => F.mapArrow.obj (f j)) S := by
  refine Prod.ext (Set.ext fun z => ⟨?_, ?_⟩) ?_
  · rintro ⟨y, ⟨hy, hn⟩, rfl⟩
    exact ⟨⟨y, hy, rfl⟩, hn⟩
  · rintro ⟨⟨y, hy, rfl⟩, hn⟩
    exact ⟨y, ⟨hy, hn⟩, rfl⟩
  · simp only [mapSpaceFigure, Figure.vertices, image_union, image_image]

/-- Chords of a diagram with the colours carried along. -/
theorem hasChords_map (hF : IsStrictOnObjects F) {D : Diagram A B} (h : D.HasChords s x X)
    (hA : A'.pts = LatticeConjectures.Skein.mapPt F '' A.pts)
    (hB : B'.pts = LatticeConjectures.Skein.mapPt F '' B.pts) :
    (Recolour.diagram hF D hA hB).HasChords s x fun j => F.obj (X j) := by
  have hfig := Recolour.figure_diagram hF D hA hB
  refine ⟨fun j => (h.hasChord j).recolour (fun c => ⟨c, fun _ _ => rfl⟩) (fun z hz => ?_)
    (fun z hz => ?_) fun z hz top e => ?_, h.disjoint⟩
  · rw [hfig] at hz
    obtain ⟨y, hy, rfl⟩ := hz
    exact ⟨_, hy⟩
  · exact ⟨F.obj z.2.2.2, by rw [hfig]; exact ⟨z, hz, rfl⟩⟩
  · rw [hfig] at hz
    obtain ⟨y, hy, rfl⟩ := hz
    exact congrArg F.obj ((h.hasChord j).foot y hy top e).1

/-- Chords of annuli of a recoloured diagram. -/
theorem hasChords_of_isRecolouring {n : ℕ} {s : Fin n → ℝ × ℝ → ℝ × ℝ × ℝ} {x : Fin n → Bool → ℝ}
    {X : Fin n → C} {D D' : Diagram A B} (h : D.HasChords s x X) {κ : Fin n → Fin D.graph.ribbons}
    (hκ : Function.Injective κ)
    (hs : ∀ j, (fun q => s j (chord (x j false) (x j true) q)) '' Icc 0 1 ⊆
      D.strand (κ j) '' Icc 0 1) {Y : Fin n → C} (hD' : D.IsRecolouring κ Y D') :
    D'.HasChords s x Y := by
  obtain ⟨h2, h1⟩ := hD'
  refine ⟨fun j => (h.hasChord j).recolour (fun c => ?_) (fun z hz => ?_)
    (fun z hz => ?_) fun z hz top e => ?_, h.disjoint⟩
  · obtain ⟨c', hc'⟩ := h2.le ⟨c, rfl⟩
    exact ⟨c', fun q hq => (congrFun (congrArg Prod.fst hc') ⟨q, hq⟩).symm⟩
  · rw [h1] at hz
    obtain ⟨Z, hZ, -⟩ := hz
    exact ⟨Z, hZ⟩
  · by_cases hz' : ∃ i, ∃ t ∈ Icc (0 : ℝ) 1, z.1 = D.strand (κ i) t
    · obtain ⟨i, t, ht, e⟩ := hz'
      exact ⟨Y i, h1.ge ⟨_, hz, Or.inr ⟨i, t, ht, e, rfl⟩⟩⟩
    · push Not at hz'
      exact ⟨z.2.2.2, h1.ge ⟨_, hz, Or.inl ⟨hz', rfl⟩⟩⟩
  · obtain ⟨t, ht, et⟩ := hs j ⟨_, level_mem_Icc top, rfl⟩
    rw [h1] at hz
    obtain ⟨Z, -, ⟨hne, -⟩ | ⟨i, t', ht', e', he⟩⟩ := hz
    · exact absurd (e.trans et.symm) (hne j t ht)
    · rw [he, hκ (D.strand_injective _ _ _ _ ht' ht (e'.symm.trans (e.trans et.symm))).1]

omit [MonoidalCategory V] [RightRigidCategory V] in
/-- Recolourings of two diagrams with one figure along the same annuli have one figure. -/
theorem figure_eq_of_isRecolouring {n : ℕ} {D D₀ D' D₀' : Diagram A B}
    {κ : Fin n → Fin D.graph.ribbons} {κ₀ : Fin n → Fin D₀.graph.ribbons} {Y : Fin n → C}
    (h : D.figure = D₀.figure) (hκ : ∀ j, D.strand (κ j) = D₀.strand (κ₀ j))
    (hD : D.IsRecolouring κ Y D') (hD₀ : D₀.IsRecolouring κ₀ Y D₀') : D'.figure = D₀'.figure := by
  refine Prod.ext ?_ ?_
  · rw [hD.2, hD₀.2]
    simp only [hκ, h]
  · rw [hD.1, hD₀.1, h]

omit [MonoidalCategory V] [RightRigidCategory V] in
/-- Annuli that have a colour already are recoloured by it. -/
theorem isRecolouring_self {n : ℕ} {D : Diagram A B} {κ : Fin n → Fin D.graph.ribbons}
    {Y : Fin n → C} (h : ∀ j, D.colouring.ribbon (κ j) = Y j) : D.IsRecolouring κ Y D := by
  refine ⟨rfl, Set.ext fun z => ⟨fun hz => ⟨_, hz, ?_⟩, ?_⟩⟩
  · by_cases hz' : ∃ i, ∃ t ∈ Icc (0 : ℝ) 1, z.1 = D.strand (κ i) t
    · obtain ⟨i, t, ht, e⟩ := hz'
      obtain ⟨r, t', ht', a, -, b, -, c, rfl⟩ := hz
      refine Or.inr ⟨i, t, ht, e, ?_⟩
      rw [← h i, ← (D.strand_injective _ _ _ _ ht' ht e).1]
    · push Not at hz'
      exact Or.inl ⟨hz', rfl⟩
  · obtain ⟨p, τ, ν, X⟩ := z
    rintro ⟨Z, hZ, ⟨-, rfl⟩ | ⟨i, t, ht, e, rfl⟩⟩
    · exact hZ
    · obtain ⟨r, t', ht', a, ha, b, hb, c, e'⟩ := hZ
      obtain ⟨rfl, rfl, rfl, rfl⟩ : _ ∧ _ ∧ _ ∧ _ := by simpa [Prod.mk.injEq] using e'
      obtain rfl := (D.strand_injective _ _ _ _ ht' ht e).1
      exact ⟨κ i, t', ht', a, ha, b, hb, c, by rw [← h i]⟩

omit [MonoidalCategory V] [RightRigidCategory V] in
/-- Recolouring annuli twice. -/
theorem isRecolouring_of_isRecolouring {n : ℕ} {D D₁ D' : Diagram A B}
    {κ : Fin n → Fin D.graph.ribbons} {κ₁ : Fin n → Fin D₁.graph.ribbons} {Y₁ Y : Fin n → C}
    (h₁ : D.IsRecolouring κ Y₁ D₁) (hκ : ∀ j, D₁.strand (κ₁ j) = D.strand (κ j))
    (h : D.IsRecolouring κ Y D') : D₁.IsRecolouring κ₁ Y D' := by
  refine ⟨h.1.trans h₁.1.symm, h.2.trans (Set.ext fun z => ?_)⟩
  rw [h₁.2]
  simp only [hκ]
  constructor
  · rintro ⟨X, hX, ⟨hne, e⟩ | ⟨i, t, ht, hp, e⟩⟩
    · exact ⟨X, ⟨X, hX, Or.inl ⟨hne, rfl⟩⟩, Or.inl ⟨hne, e⟩⟩
    · exact ⟨Y₁ i, ⟨X, hX, Or.inr ⟨i, t, ht, hp, rfl⟩⟩, Or.inr ⟨i, t, ht, hp, e⟩⟩
  · rintro ⟨X, ⟨X', hX', ⟨-, rfl⟩ | ⟨i, t, ht, hp, -⟩⟩, h'⟩
    · exact ⟨X, hX', h'⟩
    · refine ⟨X', hX', h'.elim (fun h' => absurd hp (h'.1 i t ht)) Or.inr⟩

/-- The colour of an annulus with a chord. -/
theorem colour_eq_of_hasChords {n : ℕ} {s : Fin n → ℝ × ℝ → ℝ × ℝ × ℝ} {x : Fin n → Bool → ℝ}
    {X : Fin n → C} {D : Diagram A B} (h : D.HasChords s x X) {κ : Fin n → Fin D.graph.ribbons}
    (hs : ∀ j, (fun q => s j (chord (x j false) (x j true) q)) '' Icc 0 1 ⊆
      D.strand (κ j) '' Icc 0 1) (j : Fin n) : D.colouring.ribbon (κ j) = X j := by
  obtain ⟨t, ht, e⟩ := hs j ⟨_, level_mem_Icc true, rfl⟩
  exact ((h.hasChord j).foot _ (D.mem_figure_fst (κ j) ht 0) true e).1

end Colours

section Pairs

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {n : ℕ}
  {K : C} {V : Fin n → C} (e : ∀ j, Retract (V j) K)
  {Λ : Diagram (Boundary.empty : Boundary C) Boundary.empty} {κ : Fin n → Fin Λ.graph.ribbons}
  {s : Fin n → ℝ × ℝ → ℝ × ℝ × ℝ} {x : Fin n → Bool → ℝ}

/-- The identity of the retract with the idempotent of the object. -/
def pairVertex (j : Fin n) : (⟨V j, K, e j⟩ : RetractPair C) ⟶ ⟨V j, K, e j⟩ :=
  (𝟙 (V j), (e j).r ≫ (e j).i)

omit [MonoidalCategory C] [RightRigidCategory C] in
theorem isExtended_pairVertex (j : Fin n) : IsExtended (pairVertex e j) := by
  simp [IsExtended, pairVertex]

/-- **The diagram coloured by the pairs**, with a coupon on every annulus: its coupons are cut, and
every ribbon with two different colours ends at a coupon which is extended. -/
theorem isCut_and_exists_isExtended (hann : ∀ j, Λ.graph.annular (κ j) = true)
    {Y W : Diagram (Boundary.empty : Boundary (RetractPair C)) Boundary.empty}
    (hY : (Recolour.closed (isStrictOnObjects_const C) Λ).IsRecolouring κ
      (fun j => ⟨V j, K, e j⟩) Y)
    (hs : ∀ j, (fun q => s j (chord (x j false) (x j true) q)) '' Icc 0 1 ⊆
      Λ.strand (κ j) '' Icc 0 1)
    (hW : W.figure = Y.figure.vertices s x (fun j => Arrow.mk (pairVertex e j)) univ) :
    (∀ c, IsCut (W.colouring.coupon c)) ∧
      ∀ r, ¬ IsIso (W.colouring.ribbon r).retract.i →
        ∃ c top, ∃ b ∈ W.graph.legs c top, b.1 = r ∧ IsExtended (W.colouring.coupon c) := by
  have hΛ := Recolour.figure_diagram (isStrictOnObjects_const C) Λ Recolour.empty_pts_eq_image
    Recolour.empty_pts_eq_image
  -- a coupon is one of the diagram or one of the new ones
  have hcoup (c) : (∃ c', (∀ q ∈ unitSquare, W.plaque c q = Λ.plaque c' q) ∧
        IsCut (W.colouring.coupon c)) ∨ IsExtended (W.colouring.coupon c) := by
    have hc : (unitSquare.domRestrict (W.plaque c), Arrow.mk (W.colouring.coupon c)) ∈
        W.figure.2 := ⟨c, rfl⟩
    rw [hW] at hc
    obtain hc | ⟨j, -, hj⟩ := hc
    · rw [hY.1, hΛ] at hc
      obtain ⟨_, ⟨c', rfl⟩, e'⟩ := hc
      refine Or.inl ⟨c', fun q hq => (congrFun (congrArg Prod.fst e') ⟨q, hq⟩).symm, ?_⟩
      refine (congrArg (fun a : Arrow (RetractPair C) => IsCut a.hom) (congrArg Prod.snd e')).mp ?_
      exact ((Category.id_comp _).trans (Category.comp_id _)).symm
    · exact Or.inr ((congrArg (fun a : Arrow (RetractPair C) => IsExtended a.hom)
        (congrArg Prod.snd hj)).mp (isExtended_pairVertex e j))
  refine ⟨fun c => (hcoup c).elim (fun h => h.choose_spec.2) IsExtended.isCut, fun r hr => ?_⟩
  -- the ribbon lies on the annuli
  have hon : ∀ t ∈ Icc (0 : ℝ) 1, ∃ j, ∃ t' ∈ Icc (0 : ℝ) 1, W.strand r t = Λ.strand (κ j) t' := by
    intro t ht
    have hz := W.mem_figure_fst r ht 0
    rw [hW] at hz
    have hz' := hz.1
    rw [hY.2] at hz'
    obtain ⟨Z, hZ, ⟨-, e'⟩ | ⟨i, t', ht', e', -⟩⟩ := hz'
    · rw [hΛ] at hZ
      obtain ⟨y, -, hy⟩ := hZ
      obtain rfl : RetractPair.const.obj y.2.2.2 = Z := congrArg (fun z => z.2.2.2) hy
      exact absurd ((congrArg (fun Y : RetractPair C => IsIso Y.retract.i) e').mpr
        (inferInstanceAs (IsIso (𝟙 _)))) hr
    · exact ⟨i, t', ht', e'⟩
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  -- it is not closed
  have hopen : W.graph.annular r = false := by
    by_contra hr'
    replace hr' : W.graph.annular r = true := by simpa using hr'
    have hper : range (W.strand r) ⊆ W.strand r '' Icc 0 1 := by
      rintro _ ⟨t, rfl⟩
      obtain ⟨m, hm⟩ := exists_fract_eq t
      exact ⟨t + m, ⟨hm.1, hm.2.le⟩, W.strand_add_intCast hr' t m⟩
    obtain ⟨ρ, hρ, hsub⟩ := Λ.exists_annular_of_range_subset (W.strand_contDiff r).continuous
      (W.annular_periodic r hr').1 (fun _ _ h => W.exists_int_of_strand_eq hr' h) (by
        intro p hp
        obtain ⟨t, ht, rfl⟩ := hper hp
        obtain ⟨j, t', ht', e'⟩ := hon t ht
        exact mem_iUnion.2 ⟨κ j, t', ht', e'.symm⟩)
    have heq := range_eq_of_range_subset (W.strand_contDiff r).continuous
      (W.annular_periodic r hr').1 (fun _ _ h => W.exists_int_of_strand_eq hr' h)
      (Λ.strand_contDiff ρ).continuous (Λ.annular_periodic ρ hρ).1
      (fun _ _ h => Λ.exists_int_of_strand_eq hρ h) (hsub.trans (image_subset_range _ _))
    obtain ⟨j, t', ht', e'⟩ := hon 0 h0
    obtain ⟨t'', ht'', e''⟩ := hsub (mem_range_self 0)
    obtain rfl := (Λ.strand_injective _ _ _ _ ht'' ht' (e''.trans e')).1
    have h2 : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
    obtain ⟨u, -, hu⟩ := hs j ⟨1 / 2, Ioo_subset_Icc_self h2, rfl⟩
    obtain ⟨t, ht, e₁⟩ := hper (heq ▸ ⟨u, rfl⟩ : Λ.strand (κ j) u ∈ range (W.strand r))
    have hz := W.mem_figure_fst r ht 0
    rw [hW] at hz
    exact hz.2 j (mem_univ j) ⟨1 / 2, h2, hu.symm.trans e₁.symm⟩
  -- so it ends at a coupon, which is a new one
  obtain ⟨c, top, hleg⟩ : ∃ c top, (r, false) ∈ W.graph.legs c top := by
    by_contra hfree
    push Not at hfree
    exact W.not_isFree_empty (r, false) ⟨hopen, hfree⟩
  refine ⟨c, top, _, hleg, rfl, (hcoup c).resolve_left ?_⟩
  rintro ⟨c', hc', -⟩
  obtain ⟨y, hy, hat⟩ := W.exists_isLegAt hleg
  obtain ⟨j, t', -, e'⟩ := hon 0 h0
  have hq : (y, level top) ∈ unitSquare := ⟨⟨hy.1.le, hy.2.le⟩, level_mem_Icc top⟩
  refine Λ.strand_ne_plaque_of_annular (hann j) t' c' hq ?_
  rw [← e', ← hc' _ hq, ← hat.1]
  simp [level]

end Pairs

section Value

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [BraidedCategory C] [RigidCategory C]
  {θ : 𝟭 C ≅ 𝟭 C} {n : ℕ} {K : C} {V : Fin n → C}
  {Λ : Diagram (Boundary.empty : Boundary C) Boundary.empty} {κ : Fin n → Fin Λ.graph.ribbons}
  {s : Fin n → ℝ × ℝ → ℝ × ℝ × ℝ} {x : Fin n → Bool → ℝ}

/-- **Annuli with a coupon coloured by the idempotent of a retract** have the value of the annuli
coloured by the retracts. -/
theorem presentedVal_eq_of_retract (hθ : TensorCat.IsModular k θ) (e : ∀ j, Retract (V j) K)
    (hκ : Function.Injective κ) (hann : ∀ j, Λ.graph.annular (κ j) = true)
    (h : Λ.HasChords s x fun _ => K)
    (hs : ∀ j, (fun q => s j (chord (x j false) (x j true) q)) '' Icc 0 1 ⊆
      Λ.strand (κ j) '' Icc 0 1)
    {W Λ' : Diagram (Boundary.empty : Boundary C) Boundary.empty}
    (hW : W.figure = Λ.figure.vertices s x (fun j => Arrow.mk ((e j).r ≫ (e j).i)) univ)
    (hΛ' : Λ.IsRecolouring κ V Λ') :
    W.presentedVal hθ.1.2 Boundary.isCentred_empty Boundary.isCentred_empty =
      Λ'.presentedVal hθ.1.2 Boundary.isCentred_empty Boundary.isCentred_empty := by
  let F := isStrictOnObjects_const C
  let P (j : Fin n) : RetractPair C := ⟨V j, K, e j⟩
  have hΛ := Recolour.figure_diagram F Λ Recolour.empty_pts_eq_image Recolour.empty_pts_eq_image
  obtain ⟨Y, hY⟩ := (Recolour.closed F Λ).exists_isRecolouring_of_annular κ hκ hann P
  have hchY : Y.HasChords s x P := hasChords_of_isRecolouring
    (hasChords_map F h Recolour.empty_pts_eq_image Recolour.empty_pts_eq_image) hκ hs hY
  obtain ⟨Wp, hWp⟩ := hchY.exists_figure_eq (pairVertex e) finite_univ
  obtain ⟨hcut, hext⟩ := isCut_and_exists_isExtended e hann hY hs hWp
  obtain ⟨E, E', hE, hE', he⟩ := RetractPair.exists_isPresentedBy hθ Wp hcut hext
  have hfig {G : RetractPair C ⥤ C} (hG : IsStrictOnObjects G)
      (hG' : ∀ T : Figure C, mapSpaceFigure G (mapSpaceFigure const T) = T)
      {Λ₁ : Diagram (Boundary.empty : Boundary C) Boundary.empty}
      (hΛ₁ : Λ.IsRecolouring κ (fun j => G.obj (P j)) Λ₁) : (Recolour.closed hG Wp).figure =
        Λ₁.figure.vertices s x (fun j => G.mapArrow.obj (Arrow.mk (pairVertex e j))) univ := by
    rw [Recolour.figure_diagram, hWp, mapSpaceFigure_vertices, ← Recolour.figure_diagram hG Y
      Recolour.empty_pts_eq_image Recolour.empty_pts_eq_image]
    refine congrArg (fun T => Figure.vertices T s x _ univ) (figure_eq_of_isRecolouring
      (D := Recolour.closed hG (Recolour.closed F Λ)) (D₀ := Λ) (κ := κ) (κ₀ := κ) ?_
      (fun _ => rfl) (Recolour.isRecolouring hG hY _ _) hΛ₁)
    rw [Recolour.figure_diagram, hΛ, hG']
  have h₁ := hfig (isStrictOnObjects_small C) (fun T => by
    simp only [mapSpaceFigure, image_image]
    exact Prod.ext (image_id' _) (image_id' _)) hΛ'
  have h₂ := hfig (isStrictOnObjects_big C) (fun T => by
    simp only [mapSpaceFigure, image_image]
    exact Prod.ext (image_id' _) (image_id' _))
      (isRecolouring_self fun j => colour_eq_of_hasChords h hs j)
  have hr := hasChords_of_isRecolouring h hκ hs hΛ'
  rw [← hr.presentedVal_eq hθ.1.2 Boundary.isCentred_empty Boundary.isCentred_empty finite_univ h₁,
    presentedVal_eq_of_figure_eq hθ.1.2 Boundary.isCentred_empty Boundary.isCentred_empty
      (hW.trans h₂.symm), presentedVal_of_isPresentedBy hθ.1.2 hE,
    presentedVal_of_isPresentedBy hθ.1.2 hE', he]

end Value

end ReshetikhinTuraev

end
