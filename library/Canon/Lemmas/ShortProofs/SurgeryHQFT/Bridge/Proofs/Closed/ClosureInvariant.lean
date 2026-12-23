/-
The invariant of a graph beside some components of a drawn closed braid, by round closures.
-/
import Canon.Lemmas.ShortProofs.SurgeryHQFT.Bridge.Proofs.Closed.DrawnLink
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.AnyUniverse.ClosureInvariant

/-!
# The invariant through the round closure of a drawing

The surgery link runs along some components of a drawn closed braid.  When, for every colouring of
these components, the link and a graph off it are the round closure of a diagram and the vertical
ribbons of its boundary, the invariant of the graph in the manifold of the surgery is the surgery
sum of the traces of the values of these diagrams.

## Main results

* `ShortProofs.SurgeryHQFT.map_linkFigure`: the coloured link after a map that turns the upward
  vector into a fixed one.
* `ShortProofs.SurgeryHQFT.isGraphInvariant_drawnClosure`: the invariant.
-/

open CategoryTheory MonoidalCategory RibbonGraphB Set FieldTheoryResults.SurgeryHQFT ReshetikhinTuraev
open DefectTQFT.SurgeryHQFT.OpenBook
open scoped Manifold ContDiff Topology Real

universe u v

noncomputable section

namespace ShortProofs.SurgeryHQFT

section Figures

variable {C : Type u} [Category.{v} C] {m : ℕ}

/-- The coloured link after a map of space whose differential takes the upward vector at the link
to a positive multiple of the field `ν`. -/
theorem map_linkFigure (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m)
    {Θ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hΘ : Differentiable ℝ Θ) {N : ℝ × ℝ × ℝ} {c : ℝ} (hc : 0 < c)
    (hN : ∀ i s, fderiv ℝ Θ (linkStrand L i s) (0, 0, 1) = c • N) (X : Fin m → C) :
    (linkFigure L X).map Θ =
      curvesFigure (fun i s => Θ (linkStrand L i s)) (fun _ _ => N) X := by
  have hd : ∀ i s, deriv (fun s => Θ (linkStrand L i s)) s =
      fderiv ℝ Θ (linkStrand L i s) (deriv (linkStrand L i) s) := fun i s =>
    ((hΘ _).hasFDerivAt.comp_hasDerivAt s
      ((contDiff_linkStrand L i).differentiable (by simp) s).hasDerivAt).deriv
  have himg : ∀ i s (a b e : ℝ) {Y : C},
      ((Θ (linkStrand L i s),
        fderiv ℝ Θ (linkStrand L i s) ((a * 1) • deriv (linkStrand L i) s),
        fderiv ℝ Θ (linkStrand L i s) (b • (0, 0, 1) + e • deriv (linkStrand L i) s), Y) :
          (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C) =
      (Θ (linkStrand L i s), (a * 1) • deriv (fun s => Θ (linkStrand L i s)) s,
        b • fderiv ℝ Θ (linkStrand L i s) (0, 0, 1) +
          e • deriv (fun s => Θ (linkStrand L i s)) s, Y) :=
    fun i s a b e Y => by rw [map_smul, map_add, map_smul, map_smul, hd]
  refine Prod.ext ?_ (image_empty _)
  show _ '' (⋃ i, _) = ⋃ i, _
  rw [image_iUnion]
  refine iUnion_congr fun i => ?_
  rw [← curveFigure_congr_framing (γ := fun s => Θ (linkStrand L i s)) (ν := fun _ => N)
    (ν' := fun s => fderiv ℝ Θ (linkStrand L i s) (0, 0, 1))
    fun s _ => ⟨c, hc, 0, by rw [hN, zero_smul, add_zero]⟩]
  ext z
  constructor
  · rintro ⟨_, ⟨s, hs, a, ha, b, hb, e, rfl⟩, rfl⟩
    exact ⟨s, hs, a, ha, b, hb, e, himg i s a b e⟩
  · rintro ⟨s, hs, a, ha, b, hb, e, rfl⟩
    exact ⟨_, ⟨s, hs, a, ha, b, hb, e, rfl⟩, himg i s a b e⟩

end Figures

variable {k : Type v} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [BraidedCategory C] [RigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {D₀ : k}
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type*}
  [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM} {M : Type} [TopologicalSpace M]
  [ChartedSpace HM M] [IsManifold J ∞ M] {o : Manifold.Orientation J M}
  {n m : ℕ} {w : List (Fin (n - 1) × Bool)} {f : Fin m → Fin n}
  {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m}

/-- **The invariant through the round closure of a drawing.** If the coloured link along some
components of a drawn closed braid and the figure of the graph are the round closures of diagrams,
the invariant is the surgery sum of the traces of their values, with the signature of the linking
matrix of these components. -/
theorem isGraphInvariant_drawnClosure (hθ : TensorCat.IsModular k θ)
    (hD₀ : D₀ ^ 2 = TensorCat.premodularDim k θ) [Fintype (TensorCat.SimpleClass C)]
    (hf : ∀ c c', (Braid.strandPerm w).SameCycle (f c) (f c') → c = c')
    (hL : ∀ c t, L c t = drawnLoop w (f c) t) {A : Knot.Tube L.toSphere}
    {σ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}
    (hσ : Manifold3.IsSurgeryMap (Manifold.sphereOrientation 3) A 0 1 o σ)
    (hA : ∀ c, (A.corePair c).sphereLinkingNumber 0 1 =
      linkingMatrix w (Component.mk w (f c)) (Component.mk w (f c)))
    (T : InManifold C o) (F : Figure C)
    (hF₁ : ∀ z ∈ F.1, ∀ c s, z.1 ≠ linkStrand L c s)
    (hF₂ : ∀ q ∈ F.2, ∀ e c s, q.1 e ≠ linkStrand L c s)
    (hT : T.figure = Figure.image J (σ ∘ CGP.sphereChart) F)
    {R b μ : ℝ} {τ : ℝ → ℝ} (hB : IsBox R b μ τ)
    (Arow : (Fin m → TensorCat.SimpleClass C) → Boundary C)
    (hArow : ∀ col, (Arow col).IsCentred) (Dg : ∀ col, Diagram (Arow col) (Arow col))
    (hD : ∀ col, ((Dg col).figure ⊔ (Arow col).cylinder.map (stretchHeight 1 3)).map
      (boxMap R b μ τ) = linkFigure L (fun j => (col j).out) ⊔ F) :
    IsGraphInvariant k θ D₀ T 0
      (surgeryFactor k θ D₀ ((Matrix.of fun a c =>
          linkingMatrix w (Component.mk w (f a)) (Component.mk w (f c))).map
            (Int.cast : ℤ → ℝ)).signature m *
        ∑ col, (∏ j, TensorCat.ribbonScalarDim k θ (col j).out) *
          TensorCat.endScalar k
            (TensorCat.ribbonTrace θ ((Dg col).presentedVal hθ.1.2 (hArow col) (hArow col)))) := by
  classical
  have := hθ.1.1
  have hu : Function.Bijective (algebraMap k (End (𝟙_ C))) := TensorCat.IsTensor.unit_end
  let col₀ : Fin m → TensorCat.SimpleClass C := fun _ => TensorCat.SimpleClass.unit k C
  -- the second coordinates in the boxes stay below some number less than one
  let Q : Set (ℝ × ℝ) := ⋃ col, ((fun q => (q.1, q.2.1)) '' (Dg col).support ∪
    (fun a => a.1) '' (Arow col).pts)
  have hQc : IsCompact Q := isCompact_iUnion fun col =>
    ((Dg col).isCompact_support.image (by fun_prop)).union ((Arow col).finite.image _).isCompact
  have hQsq : Q ⊆ openSquare := iUnion_subset fun col => union_subset
    (image_subset_iff.2 fun q hq => ((Dg col).mem_openSquare_and_mem_Icc_of_mem_support hq).1)
    (image_subset_iff.2 fun a ha => (Arow col).mem_openSquare a ha)
  obtain ⟨y₁, hy₁, hy⟩ : ∃ y₁ < (1 : ℝ), ∀ q ∈ Q, q.1 ≤ y₁ ∧ q.2 ≤ y₁ := by
    rcases Q.eq_empty_or_nonempty with h | h
    · exact ⟨0, one_pos, by simp [h]⟩
    · obtain ⟨q₀, hq₀, hmax⟩ := hQc.exists_isMaxOn h
        (f := fun q : ℝ × ℝ => max q.1 q.2) (by fun_prop)
      exact ⟨max q₀.1 q₀.2, max_lt (hQsq hq₀).1.2 (hQsq hq₀).2.2,
        fun q hq => max_le_iff.1 (hmax hq)⟩
  have hbox : ∀ col, ∀ p ∈ Prod.fst '' ((Dg col).figure ⊔
      (Arow col).cylinder.map (stretchHeight 1 3)).1 ∪ ⋃ q ∈ ((Dg col).figure ⊔
      (Arow col).cylinder.map (stretchHeight 1 3)).2, range q.1,
      p.1 ∈ Icc (0 : ℝ) y₁ ∧ p.2.1 ∈ Icc (0 : ℝ) y₁ := fun col p hp => by
    have hq : (p.1, p.2.1) ∈ Q :=
      mem_iUnion.2 ⟨col, FieldTheoryResults.Orbifold.mem_openSquare_of_mem_box (Dg col) hp⟩
    exact ⟨⟨(hQsq hq).1.1.le, (hy _ hq).1⟩, (hQsq hq).2.1.le, (hy _ hq).2⟩
  -- the straightened closure
  obtain ⟨Φ, hΦ, hgerm⟩ := hB.exists_straighten hy₁
  obtain ⟨Ξ, hΞo, hΞ⟩ := exists_sphereExtension hΦ
  set Θ := Φ 1
  have hΘd : Differentiable ℝ Θ := (hΦ.contDiff 1).differentiable (by simp)
  have hΘi : Function.Injective Θ := (hΦ.bijective 1).1
  have hbd : Differentiable ℝ (boxMap R b μ τ) := by
    have := hB.contDiff.differentiable (by simp)
    unfold boxMap
    fun_prop
  have hfig : ∀ col, (linkFigure L (fun j => (col j).out) ⊔ F).map Θ =
      ((Dg col).figure ⊔ (Arow col).cylinder.map (stretchHeight 1 3)).map stadium := fun col => by
    rw [← hD col, Figure.map_map hbd hΘd]
    refine Figure.map_congr (fun z hz => ?_) fun q hq e => ?_
    · have h := hbox col z.1 (Or.inl ⟨z, hz, rfl⟩)
      exact hgerm _ ⟨h.1.1, h.1.2.trans hy₁.le⟩ h.2
    · have h := hbox col (q.1 e) (Or.inr (mem_iUnion₂.2 ⟨q, hq, e, rfl⟩))
      exact (hgerm _ ⟨h.1.1, h.1.2.trans hy₁.le⟩ h.2).self_of_nhds
  -- short vertical segments at the link go to horizontal segments
  set ε₀ := μ * (1 - y₁)
  have hε₀ : 0 < ε₀ := mul_pos hB.scale_pos (sub_pos.2 hy₁)
  have hseg : ∀ i s (u : ℝ), u ∈ Icc 0 ε₀ → Θ (linkStrand L i s + (0, 0, u)) =
      Θ (linkStrand L i s) + (u / μ) • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) := by
    intro i s u hu'
    have hmem : linkStrand L i s ∈
        Prod.fst '' (linkFigure L (fun j => (col₀ j).out) ⊔ F).1 := by
      refine ⟨(linkStrand L i (Int.fract s), _, _, _), Or.inl (mem_iUnion.2
        ⟨i, Int.fract s, ⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩, 1, one_pos, 1, one_pos,
          0, rfl⟩), ?_⟩
      show linkStrand L i (Int.fract s) = _
      conv_rhs => rw [← Int.fract_add_floor s]
      simpa using ((periodic_linkStrand L i).int_mul ⌊s⌋ (Int.fract s)).symm
    rw [← hD col₀] at hmem
    obtain ⟨_, ⟨z, hz, rfl⟩, hzp⟩ := hmem
    obtain ⟨hzx, hzy⟩ := hbox col₀ z.1 (Or.inl ⟨z, hz, rfl⟩)
    obtain ⟨⟨x₀, y₀, u₀⟩, Z⟩ := z
    have hu : u / μ ∈ Icc 0 (1 - y₁) :=
      ⟨div_nonneg hu'.1 hB.scale_pos.le, (div_le_iff₀ hB.scale_pos).2
        (by linarith [show u ≤ μ * (1 - y₁) from hu'.2])⟩
    have e : linkStrand L i s + (0, 0, u) = boxMap R b μ τ (x₀ + u / μ, y₀, u₀) := by
      rw [← hzp]
      simp only [boxMap, Prod.mk_add_mk, add_zero]
      congr 2
      have := hB.scale_pos.ne'
      field_simp
      ring
    have h₁ : Θ (boxMap R b μ τ (x₀ + u / μ, y₀, u₀)) = stadium (x₀ + u / μ, y₀, u₀) :=
      (hgerm (x₀ + u / μ, y₀, u₀) ⟨by linarith [hzx.1, hu.1], by linarith [hzx.2, hu.2]⟩
        hzy).self_of_nhds
    have h₀ : Θ (boxMap R b μ τ (x₀, y₀, u₀)) = stadium (x₀, y₀, u₀) :=
      (hgerm (x₀, y₀, u₀) ⟨hzx.1, hzx.2.trans hy₁.le⟩ hzy).self_of_nhds
    rw [e, h₁, ← hzp, h₀, stadium_apply, stadium_apply]
    simp [Prod.smul_mk]
  have hd : ∀ i s, fderiv ℝ Θ (linkStrand L i s) (0, 0, 1) =
      μ⁻¹ • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) := by
    intro i s
    have h₁ : HasDerivAt (fun u : ℝ => Θ (linkStrand L i s + u • (0, 0, 1)))
        (fderiv ℝ Θ (linkStrand L i s) (0, 0, 1)) 0 :=
      (hΘd _).hasFDerivAt.comp_hasDerivAt_of_eq 0
        (((hasDerivAt_id (0 : ℝ)).smul_const ((0 : ℝ), (0 : ℝ), (1 : ℝ))).const_add _
          |>.congr_deriv (one_smul _ _)) (by simp)
    have h₂ : HasDerivWithinAt (fun u : ℝ => Θ (linkStrand L i s + u • (0, 0, 1)))
        (μ⁻¹ • ((1 : ℝ), (0 : ℝ), (0 : ℝ))) (Icc 0 ε₀) 0 := by
      have hl : HasDerivAt (fun u : ℝ => Θ (linkStrand L i s) +
          (u / μ) • ((1 : ℝ), (0 : ℝ), (0 : ℝ))) (μ⁻¹ • ((1 : ℝ), (0 : ℝ), (0 : ℝ))) 0 :=
        ((((hasDerivAt_id (0 : ℝ)).div_const μ).smul_const ((1 : ℝ), (0 : ℝ), (0 : ℝ))).const_add
          (Θ (linkStrand L i s))).congr_deriv (by simp)
      refine hl.hasDerivWithinAt.congr_of_mem (fun u hu' => ?_)
        (show (0 : ℝ) ∈ Icc 0 ε₀ from ⟨le_rfl, hε₀.le⟩)
      rw [← hseg i s u hu']
      simp [Prod.smul_mk]
    exact (uniqueDiffOn_Icc hε₀ 0 ⟨le_rfl, hε₀.le⟩).eq_deriv _ h₁.hasDerivWithinAt h₂
  -- the closures and the moved link
  let S : Fin m → ℝ → ℝ × ℝ × ℝ := fun i s => Θ (linkStrand L i s)
  let N : Fin m → ℝ → ℝ × ℝ × ℝ := fun _ _ => (1, 0, 0)
  choose Γ hΓ hval using fun col => exists_closure k hθ.1.2 (hArow col) (Dg col)
  have hΓ' : ∀ col, (Γ col).figure = curvesFigure S N (fun j => (col j).out) ⊔ F.map Θ :=
    fun col => by
      rw [hΓ, ← hfig, show S = fun i s => Θ (linkStrand L i s) from rfl,
        ← map_linkFigure L hΘd (inv_pos.2 hB.scale_pos) hd]
      exact Prod.ext (image_union _ _ _) (image_union _ _ _)
  have hLS : IsLoopSystem S N := by
    refine ⟨fun i => (hΦ.contDiff 1).comp (contDiff_linkStrand L i), fun i => contDiff_const,
      fun i => ⟨fun s => congrArg Θ (periodic_linkStrand L i s), fun _ => rfl⟩,
      fun i s _ => ?_, fun i j s hs s' hs' e => linkStrand_injective L hs hs' (hΘi e),
      fun i s hs => ?_⟩
    · have h := linearIndependent_linkStrand_drawn hL i s
      have hSd : deriv (S i) s = fderiv ℝ Θ (linkStrand L i s) (deriv (linkStrand L i) s) :=
        ((hΘd _).hasFDerivAt.comp_hasDerivAt s
          ((contDiff_linkStrand L i).differentiable (by simp) s).hasDerivAt).deriv
      rw [LinearIndependent.pair_iff] at h ⊢
      intro a c hac
      have h' := h a (c * μ) ((hΦ.bijective_fderiv 1 (linkStrand L i s)).1 (by
        rw [map_add, map_smul, map_smul, map_zero, ← hSd, hd, smul_smul,
          mul_inv_cancel_right₀ hB.scale_pos.ne']
        exact hac))
      exact ⟨h'.1, (mul_eq_zero.1 h'.2).resolve_right hB.scale_pos.ne'⟩
    · have hmem : (S i s, (1 * (1 : ℝ)) • deriv (S i) s,
          (1 : ℝ) • N i s + (0 : ℝ) • deriv (S i) s, (col₀ i).out) ∈ (Γ col₀).figure.1 := by
        rw [hΓ']
        exact Or.inl (mem_iUnion.2 ⟨i, s, hs, 1, one_pos, 1, one_pos, 0, rfl⟩)
      obtain ⟨r, s', hs', a, -, b', -, c, e⟩ := hmem
      rw [show S i s = (Γ col₀).strand r s' from congrArg Prod.fst e]
      exact (Γ col₀).strand_mem_openCube r s' hs' fun e' he => by
        obtain ⟨top, a', ha', -⟩ := (Γ col₀).free_end _ he
        cases top <;> simp [Boundary.empty] at ha'
  -- the compact set of the graph and the straight tube
  obtain ⟨-, -, -, -, -, hemb, -⟩ := id hσ
  have hFp : ∀ p ∈ Prod.fst '' F.1 ∪ ⋃ q ∈ F.2, range q.1, ∀ c s, p ≠ linkStrand L c s := by
    rintro p (⟨z, hz, rfl⟩ | hp)
    · exact hF₁ z hz
    · obtain ⟨q, hq, e, rfl⟩ := mem_iUnion₂.1 hp
      exact hF₂ q hq e
  have hK := isCompact_points hemb hT hFp
  obtain ⟨Tb, δ, σ₀, hδ, hδb, hσ₀, hlk, hline, hagree⟩ :=
    exists_straightDrawnTube hf hL hσ hA (hK.image Skein.ofCoords3.continuous)
      (fun c u ⟨p, hp, e⟩ => hFp p hp c (u / (2 * π)) (by
        rw [linkStrand, mul_div_cancel₀ _ (by positivity), ← e, Skein.coords3_ofCoords3]))
      hε₀
  obtain ⟨Λ, κ, hκ, hκp, hΛ, hrest⟩ :=
    exists_reparametrised hLS (hΓ' col₀) (hK.image (hΦ.contDiff 1).continuous).isClosed
      (by
        rintro _ ⟨z, hz, rfl⟩
        exact ⟨z.1, Or.inl ⟨z, hz, rfl⟩, rfl⟩)
      (fun i s ⟨p, hp, e⟩ => hFp p hp i s (hΘi e))
      (by
        rintro _ ⟨q, hq, rfl⟩ e i s h
        exact hF₂ q hq e i s (hΘi h))
  set Tb' := Tb.toSphere.mapDiffeo Ξ
  have hσ₁ : Manifold3.IsSurgeryMap (Manifold.sphereOrientation 3) Tb' 0 1 o (σ₀ ∘ Ξ.symm) :=
    isSurgeryMap_comp_symm hσ₀ Ξ hΞo.diffeomorph_symm hΞo Tb' fun i z => rfl
  have hmat : ((L.toSphere.mapDiffeo Ξ).linkingMatrix fun c =>
      (Tb'.corePair c).sphereLinkingNumber 0 1) =
        Matrix.of fun a c => linkingMatrix w (Component.mk w (f a)) (Component.mk w (f c)) := by
    ext a c
    show (if a = c then _ else _) = linkingMatrix w _ _
    rcases eq_or_ne a c with rfl | hac
    · rw [if_pos rfl, show Tb'.corePair a = (Tb.toSphere.corePair a).mapDiffeo Ξ from
        Knot.Link.ext fun _ _ => rfl, Knot.Link.sphereLinkingNumber_mapDiffeo _ _ hΞo, hlk]
    · rw [if_neg hac, Knot.Link.sphereLinkingNumber_mapDiffeo _ _ hΞo,
        Knot.Link.sphereLinkingNumber_toSphere, linkingNumber_drawn hf hL hac]
  refine ⟨⟨hθ, fun X _ => TensorCat.IsLocallyFinite.bijective_algebraMap_end k X⟩, hD₀,
    inferInstance, m, _, Tb', σ₀ ∘ Ξ.symm, Λ, κ, _,
    ⟨hσ₁, hκ, fun i => ⟨(hκp i).1, (hκp i).2.1, δ / μ, div_pos hδ hB.scale_pos, fun s c hc => ?_⟩,
      ?_⟩,
    fun col => ?_, by rw [anomalyFactor, zpow_zero, _root_.one_mul, hmat]⟩
  · show _ = Ξ (Knot.stereoInv (Tb i (2 * π * s, (c : ℂ))))
    have hu' : c * δ ∈ Icc 0 ε₀ :=
      ⟨mul_nonneg hc.1 hδ.le, (mul_le_of_le_one_left hδ.le hc.2).trans hδb⟩
    rw [(hκp i).2.2.1, (hκp i).2.2.2, hline i _ c hc, ← mul_div_assoc, show S i s + (c * δ / μ) • N i s =
      Θ (linkStrand L i s + (0, 0, c * δ)) from (hseg i s (c * δ) hu').symm, ← hΞ,
      CGP.sphereChart_eq_stereoInv]
    congr 2
    ext j
    fin_cases j <;> simp [linkStrand, Skein.ofCoords3_apply, Knot.coords3_apply]
  · rw [hrest, hT]
    refine (Figure.image_map_of_eventuallyEq F (fun z _ => hΘd _) (fun z hz => ?_)
      (fun z hz => ?_) fun q hq e => ?_).symm
    · refine MDifferentiableAt.comp (I' := 𝓡 3)
        (M' := Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) _ ?_ ?_
      · obtain ⟨-, -, -, -, -, -, hgs, -⟩ := hσ₁
        have hz' : CGP.sphereChart (Θ z.1) ∈ (L.toSphere.mapDiffeo Ξ).complement := by
          simp only [Knot.Link.mem_complement]
          intro c u e
          rw [← hΞ] at e
          have e' := (Knot.stereoInv_injective ((Ξ.injective e).trans
            (CGP.sphereChart_eq_stereoInv _)) : L c u = _)
          refine hF₁ z hz c (u / (2 * π)) ?_
          rw [linkStrand, mul_div_cancel₀ _ (by positivity), e', Skein.coords3_ofCoords3]
        exact (contMDiffAt_subtype_iff.1 (hgs ⟨_, hz'⟩)).mdifferentiableAt (by simp)
      · rw [funext CGP.sphereChart_eq_stereoInv]
        exact (contMDiff_stereoInv_ofCoords3 _).mdifferentiableAt (by simp)
    · have hev := Skein.ofCoords3.continuous.continuousAt.eventually
        (hagree _ ⟨z.1, Or.inl ⟨z, hz, rfl⟩, rfl⟩)
      filter_upwards [hev] with p hp
      simp only [Θ, Function.comp_apply, ← hΞ, Ξ.symm_apply_apply, CGP.sphereChart_eq_stereoInv]
      exact hp
    · simp only [Θ, Function.comp_apply, ← hΞ, Ξ.symm_apply_apply, CGP.sphereChart_eq_stereoInv]
      exact (hagree _ ⟨q.1 e, Or.inr (mem_iUnion₂.2 ⟨q, hq, e, rfl⟩), rfl⟩).self_of_nhds
  · obtain ⟨E, hE, hEv⟩ := FieldTheoryResults.Orbifold.exists_isPresentedBy_value hθ.1.2 (Λ := Γ col)
      (c := TensorCat.endScalar k
        (TensorCat.ribbonTrace θ ((Dg col).presentedVal hθ.1.2 (hArow col) (hArow col)))) (by
        rw [hval col]
        conv_lhs => rw [← TensorCat.endScalar_smul_id_eq hu
          (TensorCat.ribbonTrace θ ((Dg col).presentedVal hθ.1.2 (hArow col) (hArow col)))]
        rw [Linear.smul_comp, Linear.comp_smul, Category.id_comp, eqToHom_trans, eqToHom_refl])
    refine ⟨Γ col, E, ⟨?_, ?_⟩, hE, hEv⟩
    · rw [hΛ, hΓ', hΓ']
      rfl
    · rw [hΛ, hΓ', hΓ']
      have hrange : ∀ i, Λ.strand (κ i) = S i := fun i => (hκp i).2.2.1
      simp only [hrange]
      have hoff : ∀ z ∈ (F.map Θ).1, ∀ i s, z.1 ≠ S i s := by
        rintro _ ⟨z, hz, rfl⟩ i s e
        exact hF₁ z hz i s (hΘi e)
      ext z
      constructor
      · rintro (hz | hz)
        · obtain ⟨i, s, hs, a, ha, b', hb', c, rfl⟩ := mem_iUnion.1 hz
          exact ⟨(col₀ i).out, Or.inl (mem_iUnion.2 ⟨i, s, hs, a, ha, b', hb', c, rfl⟩),
            Or.inr ⟨i, s, hs, rfl, rfl⟩⟩
        · exact ⟨z.2.2.2, Or.inr hz, Or.inl ⟨fun i s _ => hoff z hz i s, rfl⟩⟩
      · rintro ⟨X', hX | hX, hc⟩
        · obtain ⟨i, s, hs, a, ha, b', hb', c, e⟩ := mem_iUnion.1 hX
          have e₁ : z.1 = S i s := congrArg Prod.fst e
          rcases hc with ⟨hne, -⟩ | ⟨j, s', hs', hp, hV⟩
          · exact absurd e₁ (hne i s hs)
          · obtain rfl := (hLS.injective i j s hs s' hs' (e₁.symm.trans hp)).1
            refine Or.inl (mem_iUnion.2 ⟨i, s, hs, a, ha, b', hb', c, ?_⟩)
            exact Prod.ext e₁ (Prod.ext (congrArg (fun p => p.2.1) e :)
              (Prod.ext (congrArg (fun p => p.2.2.1) e :) hV))
        · rcases hc with ⟨-, hV⟩ | ⟨j, s', hs', hp, -⟩
          · subst hV
            exact Or.inr hX
          · exact absurd hp (hoff _ hX j s')

end ShortProofs.SurgeryHQFT

end
