/-
Relations between pictures in a cube give relations between the values of webs.
-/
import Canon.Lemmas.RibbonGraph.Surface.DiscValue.PictureValue
import Canon.Lemmas.Skein.SLnCounit.AgreesFigure
import Canon.Lemmas.Skein.SLnCounit.CoherentDrawings
import Canon.Lemmas.Skein.SLnCounit.ValuesEntry
import Canon.Lemmas.Skein.SLnCounit.WebValue

/-!
# Relations in a cube

Finitely many stated webs of the half-plane agree outside a box of the cube that does not reach
the wall.  If for small sizes their resolved drawings consist in an embedded cube in the box of
the figures of diagrams between centred boundaries, and agree in the rest of the box, then every
linear relation between the values of these diagrams is one between the values of the webs.

## Main definitions

* `Skein.SLnCounit.PictureInside`: the parts inside the box at small sizes.

## Main results

* `Skein.SLnCounit.sum_webVal_eq_zero_of_pictureInside`: the transfer.
-/

open CategoryTheory MonoidalCategory Set Filter RibbonGraphB TopologicalSpace
open scoped Manifold ContDiff Topology

noncomputable section

universe u

namespace Skein.SLnCounit

open SLnSkein

variable {R : Type u} [CommRing R] {n : ℕ} (v : Rˣ) {N N' : Net n}

/-! ### States -/

/-- A free end outside a set has the state of the end at the same point of a web that agrees
outside. -/
theorem Reading.Presents.state_eq {γ : Reading N} {γ' : Reading N'} {σ : Fin N.ends → Fin n}
    {σ' : Fin N'.ends → Fin n} {W W' : FramedWeb (𝓡∂ 2) (EuclideanHalfSpace 2) n}
    (h : γ.Presents σ W) (h' : γ'.Presents σ' W') {B : Set (ℝ × ℝ × ℝ)}
    (hW : W.AgreeOutside (cubeCoord ⁻¹' B) W') {i : Fin N.ends} {i' : Fin N'.ends}
    (hn : γ.pos (N.freeEnd i) ∉ B) (he : γ'.pos (N'.freeEnd i') = γ.pos (N.freeEnd i)) :
    σ' i' = σ i := by
  obtain ⟨c, e, s, -, -, -, hs, hN, hr, hσ⟩ := h
  obtain ⟨c', e', s', hp', -, -, hs', hN', hr', hσ'⟩ := h'
  set q := (endFrame e (N.freeEnd i)).proj with hq
  have hqb : q.1 ∈ (𝓡∂ 2).boundary (EuclideanHalfSpace 2) :=
    hN.mem_boundary _ i ((N.attach_eq_inl _ _).2 rfl)
  have hpq : γ.pos (N.freeEnd i) = cubeCoord q := hr.pos_eq _
  have hmem : q ∈ W.states (σ i) \ cubeCoord ⁻¹' B := by
    refine ⟨?_, fun h => hn (hpq ▸ h)⟩
    rw [hs, hσ]
    exact ⟨hqb, N.freeEnd i, rfl, rfl⟩
  rw [hW.2.2 (σ i), hs'] at hmem
  obtain ⟨⟨-, y, hy, hsy⟩, -⟩ := hmem
  have hyq : (endFrame e' (N'.freeEnd i')).proj = q :=
    injective_cubeCoord ((hr'.pos_eq _).symm.trans (he.trans hpq))
  obtain rfl : y = N'.freeEnd i' := IsWebParam.eq_of_height_eq hp' (hy.symm ▸ hqb)
    (hyq.symm ▸ hqb) (by rw [hy, hyq])
  rw [hσ', hsy]

/-- Webs that agree outside a set without end points in it have the same states in the order of
their heights. -/
theorem ofFn_states_eq [NeZero n] {D : Drawing N} {C : Choice N} {D' : Drawing N'}
    {C' : Choice N'} {B : Set (ℝ × ℝ × ℝ)} (hag : D.AgreesOutside B C D' C')
    (hag' : D'.AgreesOutside B C' D C) (hD : D.IsGood) (hD' : D'.IsGood) {γ : Reading N}
    {γ' : Reading N'} {σ : Fin N.ends → Fin n} {σ' : Fin N'.ends → Fin n}
    {W W' : FramedWeb (𝓡∂ 2) (EuclideanHalfSpace 2) n} (h : γ.Presents σ W)
    (h' : γ'.Presents σ' W') (hW : W.AgreeOutside (cubeCoord ⁻¹' B) W')
    (hpos : ∀ x, D.reading.pos x = γ.pos x) (hpos' : ∀ x, D'.reading.pos x = γ'.pos x)
    (hfree : ∀ i, D.reading.pos (N.freeEnd i) ∉ B)
    (hfree' : ∀ i, D'.reading.pos (N'.freeEnd i) ∉ B) :
    List.ofFn σ = List.ofFn σ' := by
  choose φ _ hφp hφs using hag.slot_eq hD hD' hag' hfree hfree'
  choose ψ _ hψp hψs using hag'.slot_eq hD' hD hag hfree' hfree
  have hφ : StrictMono φ := fun a b hab => hD'.embedded.end_order.lt_iff_lt.1 <| by
    simp only [hφp]
    exact hD.embedded.end_order hab
  have hψ : StrictMono ψ := fun a b hab => hD.embedded.end_order.lt_iff_lt.1 <| by
    simp only [hψp]
    exact hD'.embedded.end_order hab
  have hcard : N.ends = N'.ends := le_antisymm
    (by simpa using Fintype.card_le_of_injective φ hφ.injective)
    (by simpa using Fintype.card_le_of_injective ψ hψ.injective)
  have hcast : φ = Fin.cast hcard := (hφ.range_inj (Fin.cast_strictMono hcard)).1 <| by
    rw [(hφ.injective.bijective_of_nat_card_le (by simp [hcard])).surjective.range_eq,
      (finCongr hcard).surjective.range_eq.symm]
    rfl
  rw [List.ofFn_congr hcard σ]
  refine congrArg List.ofFn (funext fun i' => ?_)
  have e := hφp (Fin.cast hcard.symm i')
  rw [hcast, Fin.cast_cast, Fin.cast_eq_self, hpos', hpos] at e
  exact (h.state_eq h' hW (hpos _ ▸ hfree _) e).symm

/-! ### The transfer -/

variable [NeZero n]

/-- The parts of a figure that meet the box. -/
def figureWithin (B : Set (ℝ × ℝ × ℝ)) (T : Figure (VectorCat R n v)) :
    Figure (VectorCat R n v) :=
  ({z ∈ T.1 | z.1 ∈ B}, {w ∈ T.2 | ¬Disjoint (range w.1) B})

/-- The parts of a figure that miss the box. -/
def figureBeyond (B : Set (ℝ × ℝ × ℝ)) (T : Figure (VectorCat R n v)) :
    Figure (VectorCat R n v) :=
  ({z ∈ T.1 | z.1 ∉ B}, {w ∈ T.2 | Disjoint (range w.1) B})

/-- **The web has the part `F η` inside the box at small sizes `η`**: whenever a good drawing
with an adapted choice has the oriented framed points of the web in the box and its ends, and the
framings, upward directions and angles at its ends in the box are those of the field `G`, its
resolved diagrams have this part inside. -/
def PictureInside (B : Set (ℝ × ℝ × ℝ)) (W : FramedWeb (𝓡∂ 2) (EuclideanHalfSpace 2) n)
    (G : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (F : ℝ → Figure (VectorCat R n v)) : Prop :=
  ∀ ⦃N : Net n⦄ ⦃D : Drawing N⦄ ⦃C : Choice N⦄, D.IsGood → C.IsAdapted D →
    (∀ z, z.1 ∈ B → (z ∈ D.reading.framedPoints ↔ z ∈ cubeFrames W)) →
    range D.reading.pos = specialPoints W →
    (∀ x, D.reading.pos x ∈ B → D.reading.frame x = G (D.reading.pos x) ∧
      ∀ c, N.attach x = .inr c → C.up c = upOf (G (D.reading.pos x)) ∧
        C.angle x = Complex.arg
          ⟨(chartCoord (C.up c) (D.reading.frame x) (D.away x)).1,
            (chartCoord (C.up c) (D.reading.frame x) (D.away x)).2.1⟩) →
    ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ T : Diagram (∅ : Boundary (VectorCat R n v)) (topBoundary v N),
      T.shape = resolvedShape v D C η → figureWithin v B T.figure = F η

omit [NeZero n] in
/-- A diagram with the same top read at an equal boundary. -/
theorem exists_diagram_cast {A A' : Boundary (VectorCat R n v)} (e : A = A') (hA : A.IsCentred)
    (hA' : A'.IsCentred) (T : Diagram (∅ : Boundary (VectorCat R n v)) A) :
    ∃ T' : Diagram (∅ : Boundary (VectorCat R n v)) A', T'.figure = T.figure ∧
      ∀ a b, entry (T'.presentedVal (VectorCat.isRibbon_twist v) Boundary.isCentred_empty hA') a b
        = entry (T.presentedVal (VectorCat.isRibbon_twist v) Boundary.isCentred_empty hA) a b := by
  subst e
  exact ⟨T, rfl, fun _ _ => rfl⟩

omit [NeZero n] in
/-- Inside a set in the box only the part within the box counts. -/
theorem inside_toSurface_figureWithin {B : Set (ℝ × ℝ × ℝ)} {K : Set ((ℝ × ℝ) × ℝ)}
    (hK : K ⊆ surfacePt '' B) (T : Figure (VectorCat R n v)) :
    T.toSurface.inside K = (figureWithin v B T).toSurface.inside K := by
  refine Prod.ext (Set.ext fun z => ⟨?_, ?_⟩) (Set.ext fun w => ⟨?_, ?_⟩)
  · rintro ⟨⟨x, hx, rfl⟩, hz⟩
    obtain ⟨p, hp, e⟩ := hK hz
    exact ⟨⟨x, ⟨hx, surfacePt_injective (show surfacePt p = surfacePt x.1 from e) ▸ hp⟩, rfl⟩, hz⟩
  · rintro ⟨⟨x, ⟨hx, -⟩, rfl⟩, hz⟩
    exact ⟨⟨x, hx, rfl⟩, hz⟩
  · rintro ⟨⟨x, hx, rfl⟩, _, ⟨q, rfl⟩, hq⟩
    obtain ⟨p, hp, e⟩ := hK hq
    exact ⟨⟨x, ⟨hx, not_disjoint_iff.2 ⟨_, ⟨q, rfl⟩,
      surfacePt_injective (show surfacePt p = surfacePt (x.1 q) from e) ▸ hp⟩⟩, rfl⟩,
      _, ⟨q, rfl⟩, hq⟩
  · rintro ⟨⟨x, ⟨hx, -⟩, rfl⟩, hw⟩
    exact ⟨⟨x, hx, rfl⟩, hw⟩

omit [NeZero n] in
/-- Away from a set in the box figures agree when their parts within the box do there and their
parts beyond it are equal. -/
theorem outside_toSurface_eq {B : Set (ℝ × ℝ × ℝ)} {K : Set ((ℝ × ℝ) × ℝ)}
    {T T' : Figure (VectorCat R n v)} (h : figureBeyond v B T = figureBeyond v B T')
    (h' : (figureWithin v B T).toSurface.outside K = (figureWithin v B T').toSurface.outside K) :
    T.toSurface.outside K = T'.toSurface.outside K := by
  have key : ∀ T : Figure (VectorCat R n v), T.toSurface.outside K =
      ((figureWithin v B T).toSurface.outside K) ⊔ ((figureBeyond v B T).toSurface.outside K) := by
    intro T
    refine Prod.ext (Set.ext fun z => ⟨?_, ?_⟩) (Set.ext fun w => ⟨?_, ?_⟩)
    · rintro ⟨⟨x, hx, rfl⟩, hz⟩
      by_cases hB : x.1 ∈ B
      · exact Or.inl ⟨⟨x, ⟨hx, hB⟩, rfl⟩, hz⟩
      · exact Or.inr ⟨⟨x, ⟨hx, hB⟩, rfl⟩, hz⟩
    · rintro (⟨⟨x, ⟨hx, -⟩, rfl⟩, hz⟩ | ⟨⟨x, ⟨hx, -⟩, rfl⟩, hz⟩) <;> exact ⟨⟨x, hx, rfl⟩, hz⟩
    · rintro ⟨⟨x, hx, rfl⟩, hw⟩
      by_cases hB : Disjoint (range x.1) B
      · exact Or.inr ⟨⟨x, ⟨hx, hB⟩, rfl⟩, hw⟩
      · exact Or.inl ⟨⟨x, ⟨hx, hB⟩, rfl⟩, hw⟩
    · rintro (⟨⟨x, ⟨hx, -⟩, rfl⟩, hw⟩ | ⟨⟨x, ⟨hx, -⟩, rfl⟩, hw⟩) <;> exact ⟨⟨x, hx, rfl⟩, hw⟩
  rw [key T, key T', h, h']

/-- **Relations in a cube give relations between webs.** -/
theorem sum_webVal_eq_zero_of_pictureInside {m : ℕ} (c : Fin m → R)
    {W : Fin m → FramedWeb (𝓡∂ 2) (EuclideanHalfSpace 2) n} {B : Set (ℝ × ℝ × ℝ)}
    (hB : IsClosed B) (hlevel : ∀ p ∈ B, p.2.2 < 1 / 2)
    (hW : ∀ i j, (W i).AgreeOutside (cubeCoord ⁻¹' B) (W j))
    {G : Fin m → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hG : ∀ i, IsInsideFraming B (W i) (G i))
    {O : Set (ℝ × ℝ × ℝ)} (hO : IsOpen O)
    (hfr : ∀ i, ∀ z ∈ cubeFrames (W i), z.1 ∈ frontier B → z.1 ∈ O)
    (hGO : ∀ i j, EqOn (G i) (G j) O)
    (hstraight : ∀ i, (∀ p ∈ specialPoints (W i), p ∉ B) ∨
      ∀ ⦃N : Net n⦄ ⦃γ : Reading N⦄ ⦃σ : Fin N.ends → Fin n⦄, γ.Presents σ (W i) →
        ∀ x, γ.pos x ∈ B → ∀ᶠ u in 𝓝[Icc 0 1] 0,
          cross (γ.edge x.1 (intoTime x.2 u) - γ.pos x) (γ.away x) = 0)
    {ε : ℝ × ℝ × ℝ → (ℝ × ℝ) × ℝ} (hε : IsSurfaceCube openSquareOpens ε)
    (hεB : ε '' Icc 0 1 ⊆ surfacePt '' B) {X Y : Boundary (VectorCat R n v)} (hX : X.IsCentred)
    (hY : Y.IsCentred) (F : Fin m → ℝ → Figure (VectorCat R n v))
    (hF : ∀ i, PictureInside v B (W i) (G i) (F i))
    (hpart : ∀ᶠ η in 𝓝[>] (0 : ℝ), ∃ E : Fin m → Diagram X Y,
      (∀ i, (F i η).toSurface.inside (ε '' Icc 0 1) = (E i).figure.push ε) ∧
      (∀ i j, (F i η).toSurface.outside (ε '' Icc 0 1) = (F j η).toSurface.outside (ε '' Icc 0 1)) ∧
      ∑ i, c i • (E i).presentedVal (VectorCat.isRibbon_twist v) hX hY = 0) :
    ∑ i, c i * webVal v (W i) = 0 := by
  rcases isEmpty_or_nonempty (Fin m) with hm | ⟨⟨i₀⟩⟩
  · rw [Finset.univ_eq_empty, Finset.sum_empty]
  choose N γ σ hweb hγ using fun i => exists_presents (W i)
  choose μ hμ hval using fun i (δ : Reading (N i)) (hδ : δ.IsWeb) => readingVal_eq v hδ
  classical
  let μ' : ∀ i, Reading (N i) → ℝ := fun i δ => if hδ : δ.IsWeb then μ i δ hδ else 1
  -- a radius
  obtain ⟨D, C, hfam, hag, hrho, hstr, hends⟩ := exists_coherent_drawings hB hW hG hO hfr hGO hγ
    (μ := μ') (fun i δ hδ => by simp only [μ', dif_pos hδ]; exact hμ i δ hδ) one_pos
  choose Γ hΓc hΓw hΓ0 hΓ1 hgood hadapt hpos using hfam
  have hval' : ∀ i, goodVal v (D i) = readingVal v (γ i) := fun i => by
    have h1 := hΓ1 i
    simp only [μ', dif_pos (hΓw i 1 (right_mem_Icc.2 zero_le_one))] at h1
    rw [(hval i _ _ (D i) h1 (hgood i).toIsShaped).2, ← readingVal_eq_of_family v
      isPreconnected_Icc (hΓc i) (hΓw i) (left_mem_Icc.2 zero_le_one)
      (right_mem_Icc.2 zero_le_one), hΓ0]
  have hspec : ∀ i, range (D i).reading.pos = specialPoints (W i) := fun i => by
    rw [(hγ i).specialPoints_eq]
    exact congrArg range (funext (hpos i))
  have hframes : ∀ i z, z.1 ∈ B → (z ∈ (D i).reading.framedPoints ↔ z ∈ cubeFrames (W i)) := by
    intro i z hz
    rcases hstraight i with h | h
    · exact hrho i z hz fun p hp hp' => absurd hp' (h p hp)
    · exact hstr i (h (hγ i)) z hz
  have hfree : ∀ i k, (D i).reading.pos ((N i).freeEnd k) ∉ B := fun i k hk =>
    (hlevel _ hk).ne ((hgood i).placed.end_level k)
  have hfron : ∀ i x, (D i).reading.pos x ∉ frontier B := fun i x =>
    (hG i).notMem_frontier _ (hspec i ▸ mem_range_self x)
  have htop : ∀ i, topBoundary v (N i) = topBoundary v (N i₀) := fun i =>
    (hag i i₀).topBoundary_eq (hgood i) (hgood i₀) (hag i₀ i) (hfree i) (hfree i₀) v
  have hσ : ∀ i, List.ofFn (σ i) = List.ofFn (σ i₀) := fun i =>
    ofFn_states_eq (hag i i₀) (hag i₀ i) (hgood i) (hgood i₀) (hγ i) (hγ i₀) (hW i i₀)
      (hpos i) (hpos i₀) (hfree i) (hfree i₀)
  -- a small size
  choose δ r hsize using fun i => drawingVal_eq v (hgood i) (hadapt i)
  have hev : ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ i,
      ∀ T : Diagram (∅ : Boundary (VectorCat R n v)) (topBoundary v (N i)),
        T.shape = resolvedShape v (D i) (C i) η → figureWithin v B T.figure = F i η :=
    eventually_all.2 fun i =>
    hF i (hgood i) (hadapt i) (hframes i) (hspec i) fun x hx => by
      rw [hpos] at hx ⊢
      exact hends i x hx
  have hout : ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ i,
      ∀ (T : Diagram (∅ : Boundary (VectorCat R n v)) (topBoundary v (N i)))
        (T' : Diagram (∅ : Boundary (VectorCat R n v)) (topBoundary v (N i₀))),
        T.shape = resolvedShape v (D i) (C i) η → T'.shape = resolvedShape v (D i₀) (C i₀) η →
        figureBeyond v B T.figure = figureBeyond v B T'.figure := eventually_all.2 fun i =>
    ((hag i i₀).eventually_figure_outside_eq v hB (hgood i) (hgood i₀) (hadapt i) (hadapt i₀)
      (hag i₀ i) (hfron i) (hfron i₀) (hfree i) (hfree i₀)).mono
      fun η h T T' hT hT' => Prod.ext (h T T' hT hT').1 (h T T' hT hT').2
  obtain ⟨η, hη, hin, hout, E, hE, hEo, hsum⟩ :=
    ((eventually_all.2 hsize).and (hev.and (hout.and hpart))).exists
  choose T hT using fun i => (hη i).1.exists_diagram v
  choose T' hT' hT'e using fun i => exists_diagram_cast v (htop i) (isCentred_topBoundary v _)
    (isCentred_topBoundary v _) (T i)
  have hpic : SurfaceDiagram.IsCubePicture ε (fun i => (E i).figure) fun i => (T' i).toSurface := by
    refine ⟨hε, fun i => ?_, fun i j => ?_⟩
    · rw [Diagram.figure_toSurface, hT' i, inside_toSurface_figureWithin v hεB,
        hin i (T i) (hT i), hE i]
    · rw [Diagram.figure_toSurface, Diagram.figure_toSurface, hT' i, hT' j]
      refine outside_toSurface_eq v (B := B) ?_ ?_
      · rw [hout i (T i) (T i₀) (hT i) (hT i₀), hout j (T j) (T i₀) (hT j) (hT i₀)]
      · rw [hin i (T i) (hT i), hin j (T j) (hT j), hEo i j]
  have hzero := Diagram.sum_presentedVal_eq_zero_of_isCubePicture (VectorCat.isRibbon_twist v)
    Boundary.isCentred_empty (isCentred_topBoundary v (N i₀)) hX hY c T' E hpic hsum
  have hentry : ∀ i, webVal v (W i) = entry ((T' i).presentedVal (VectorCat.isRibbon_twist v)
      Boundary.isCentred_empty (isCentred_topBoundary v (N i₀))) [] (List.ofFn (σ i₀)) := by
    intro i
    rw [webVal_eq v (hγ i), hT'e i, ← shapeVal_eq v (hT i), (hη i).2,
      drawingVal_eq_goodVal v (hgood i) (hadapt i), hval' i, hσ i]
  have := congrArg (entryLinear ([] : List (Fin n)) (List.ofFn (σ i₀))) hzero
  simp only [map_sum, map_smul, map_zero, entryLinear_apply, smul_eq_mul] at this
  simpa only [hentry] using this

end Skein.SLnCounit

end
