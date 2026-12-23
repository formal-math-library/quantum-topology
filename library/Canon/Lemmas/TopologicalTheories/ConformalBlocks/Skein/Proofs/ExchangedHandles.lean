/-
Handles of a glueing with its two points exchanged.
-/
import Canon.TopologicalTheories.ConformalBlocks.AndersenUeno.Proofs.Skein.Dictionary.HandleClass
import Canon.TopologicalTheories.ConformalBlocks.AndersenUeno.Proofs.Skein.HandleExists
import Canon.TopologicalTheories.ConformalBlocks.AndersenUeno.Proofs.Skein.HandleUnique
import Canon.TopologicalTheories.ConformalBlocks.AndersenUeno.Proofs.Skein.Transfer
import Canon.Lemmas.FurtherNotions.SymmetricGlueing.Exchange
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Handle.GlueSwapMap
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Theory.RespectsEval

/-!
# Handles with the two points exchanged

The space of a handle of a glueing is one of the glueing with its two points exchanged, and its arc
is read from the other end.  In a field theory of a modular category a morphism on the arc is then
replaced by another one, which depends on it alone.

## Main results

* `FurtherNotions.IsExchangedGlueing.isHandleMap`: the space of a handle for the other order.
* `FarTopology.ConformalBlocks.exists_exchanged_coupon`: the morphism read from the other end.
-/

open AlgebraicTopology BordismB BordismB.MarkedSurface CategoryTheory DGGPR Function Metric
  MonoidalCategory Set
open BordismPresentation.ModularFunctor
open scoped Manifold ContDiff Topology

noncomputable section

universe u

namespace FurtherNotions.IsExchangedGlueing

open FarTopology.ConformalBlocks FarTopology.ConformalBlocks.Skein

variable {S S' : MarkedSurface} {p q : S.points}
  {c : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
    Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}
  {c' : Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier)) →
    Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier))}
  {G : S.Glueing p q c S'} {G' : S.Glueing q p c' S'} (h : IsExchangedGlueing G G')
  {P Q : ℂ → S.surface.carrier}

include h

/-- Glueing discs for the other order. -/
theorem isGlueingDiscs (hd : IsGlueingDiscs c P Q) : IsGlueingDiscs c' Q P := by
  obtain ⟨hP, hQ, hPQ, hc⟩ := hd
  refine ⟨hQ, hP, hPQ.symm, fun z hz hz' => ?_⟩
  have e := hc (starRingEnd ℂ z) hz' (by rwa [Complex.conj_conj])
  rw [← h.1 (rayOfNeZero ℝ (M := EuclideanSpace ℝ (Fin 2)) _ hz'), e]
  simp only [Complex.conj_conj]

/-- The marked points which stay are the same for the two orders. -/
theorem keep_eq : G'.keep = G.keep :=
  funext fun y => Subtype.ext (h.2.2 y ((G.mem_points_iff y).1 y.2).1)

omit h in
/-- The coordinates about the arc read from the other point. -/
theorem arcMap_exchange {W : BordismB S.surface S'.surface}
    {j : ℝ → S.surface.carrier → W.carrier}
    (hj : FarTopology.ConformalBlocks.IsHandleMap G W P Q j) {v : ℝ × ℂ}
    (hv : v.2 ∈ closedBall (0 : ℂ) 1) :
    FarTopology.ConformalBlocks.arcMap j Q P v =
      FarTopology.ConformalBlocks.arcMap j P Q (2 - v.1, starRingEnd ℂ v.2) := by
  simp only [FarTopology.ConformalBlocks.arcMap]
  rcases lt_trichotomy v.1 1 with h1 | h1 | h1
  · rw [if_pos h1.le, if_neg (by linarith), sub_sub_cancel, Complex.conj_conj]
  · rw [if_pos h1.le, if_pos (by linarith), h1, show (2 : ℝ) - 1 = 1 by norm_num]
    exact (hj.2.2.2.1 1 (right_mem_Icc.2 zero_le_one) 1 (right_mem_Icc.2 zero_le_one) _ _).2
      (Or.inr ⟨rfl, rfl, starRingEnd ℂ v.2, by simpa using hv, Or.inr
        ⟨rfl, by rw [Complex.conj_conj]⟩⟩)
  · rw [if_neg (not_le.2 h1), if_pos (by linarith)]

/-- **The space of a handle** for the other order. -/
theorem isHandleMap {W : BordismB S.surface S'.surface} {j : ℝ → S.surface.carrier → W.carrier}
    (hj : FarTopology.ConformalBlocks.IsHandleMap G W P Q j) :
    FarTopology.ConformalBlocks.IsHandleMap G' W Q P j := by
  obtain ⟨hd, hc, hs, he, hr, ha, hin, ⟨ε, hε, hout⟩, hopen⟩ := id hj
  refine ⟨h.isGlueingDiscs hd, hc, hs, fun t ht t' ht' x x' => ?_, hr, fun v hv => ?_, hin,
    ⟨ε, hε, fun u hu y hy hy' => ?_⟩, fun y hy z hz hz0 => ?_⟩
  · refine (he t ht t' ht' x x').trans (or_congr_right (and_congr_right fun _ =>
      and_congr_right fun _ => ?_))
    constructor <;> rintro ⟨z, hz, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact ⟨_, by simpa using hz, Or.inr ⟨rfl, by rw [Complex.conj_conj]⟩⟩
    · exact ⟨_, by simpa using hz, Or.inl ⟨rfl, by rw [Complex.conj_conj]⟩⟩
    · exact ⟨_, by simpa using hz, Or.inr ⟨rfl, by rw [Complex.conj_conj]⟩⟩
    · exact ⟨_, by simpa using hz, Or.inl ⟨rfl, by rw [Complex.conj_conj]⟩⟩
  · let τ : (ℝ × ℂ) ≃ₘ^∞⟮𝓘(ℝ, ℝ × ℂ), 𝓘(ℝ, ℝ × ℂ)⟯ (ℝ × ℂ) :=
      { toFun := fun v => (2 - v.1, starRingEnd ℂ v.2)
        invFun := fun v => (2 - v.1, starRingEnd ℂ v.2)
        left_inv := fun v => by simp
        right_inv := fun v => by simp
        contMDiff_toFun := ((contDiff_const.sub contDiff_fst).prodMk
          (Complex.conjCLE.contDiff.comp contDiff_snd)).contMDiff
        contMDiff_invFun := ((contDiff_const.sub contDiff_fst).prodMk
          (Complex.conjCLE.contDiff.comp contDiff_snd)).contMDiff }
    have hv' : τ v ∈ Ioo (0 : ℝ) 2 ×ˢ ball (0 : ℂ) 1 := by
      obtain ⟨⟨h1, h2⟩, h3⟩ := hv
      exact ⟨⟨by show 0 < 2 - v.1; linarith, by show 2 - v.1 < 2; linarith⟩,
        by show starRingEnd ℂ v.2 ∈ ball 0 1; simpa using h3⟩
    refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
      (IsLocalDiffeomorphAt.comp (𝓡∂ (2 + 1)) W.carrier (τ.isLocalDiffeomorph v) (ha _ hv')) ?_
    filter_upwards [(isOpen_Ioo.prod isOpen_ball).mem_nhds hv] with w hw
    exact (arcMap_exchange hj (ball_subset_closedBall hw.2)).symm
  · rw [h.range_seam] at hy
    rw [h.2.2 y hy] at hy' ⊢
    exact hout u hu y hy (by rwa [union_comm])
  · rw [h.range_seam] at hy
    rw [h.2.2 y hy]
    exact (hopen y hy z hz hz0).symm

variable {D : DiscFamily S} {D' : DiscFamily S'}

/-- The families of discs fit the glueing for the other order. -/
theorem isGlueingFamily (hD : IsGlueingFamily G D D') : IsGlueingFamily G' D D' where
  discs := h.isGlueingDiscs hD.discs
  far x hq hp := union_comm _ _ ▸ hD.far x hp hq
  lift y z := by
    obtain ⟨h1, h2⟩ := hD.lift y z
    rw [h.range_seam, h.keep_eq, h.2.2 _ h2]
    exact ⟨h1, h2⟩

/-- The gluing maps for the two orders agree off the open discs. -/
theorem gluingMap_eq (hd : IsGlueingDiscs c P Q) {x : S.surface.carrier}
    (hx : x ∉ P '' ball 0 1 ∪ Q '' ball 0 1) : G'.gluingMap Q P x = G.gluingMap P Q x := by
  have hd' := h.isGlueingDiscs hd
  have seam : ∀ {w : ℂ}, w ∈ sphere (0 : ℂ) 1 →
      G'.seamPoint Q (starRingEnd ℂ w) = G.seamPoint P w := fun {w} hw => by
    have hw0 : w ≠ 0 := fun e => by simp [e] at hw
    have hw0' : starRingEnd ℂ w ≠ 0 := by simpa using hw0
    rw [Glueing.seamPoint_eq hd.1 hw0, Glueing.seamPoint_eq hd.2.1 hw0']
    exact (congrArg G'.seam (hd.2.2.2 w _ _).symm).trans (h.2.1 _)
  rcases Glueing.gluingMap_cases (G := G) hd hx with ⟨w, hw, rfl, e⟩ | ⟨w, hw, rfl, e⟩ | hx'
  · rw [e, Glueing.gluingMap_right hd' hw, seam hw]
  · rw [e, Glueing.gluingMap_left hd' hw, ← seam (Glueing.conj_mem_sphere hw), Complex.conj_conj]
  · obtain ⟨h1, h2⟩ := Glueing.gluingMap_spec (G := G) hd hx'
    refine Glueing.gluingMap_eq_of_collapse_eq hd' (union_comm _ _ ▸ hx')
      (by rwa [h.range_seam]) ((h.2.2 _ h1).trans (h2.trans ?_))
    have hP := hd.1.2.2.1
    have hQ := hd.2.1.2.2.1
    have hPQ := hd.2.2.1
    rcases shrinkMap_cases hP hQ hPQ x with ⟨w, rfl, e⟩ | ⟨w, rfl, e⟩ | ⟨h1, h2, e⟩
    · rw [e, shrinkMap_right hP hPQ.symm]
    · rw [e, shrinkMap_left hQ]
    · rw [e, shrinkMap_of_far hQ hP fun hm => hm.elim (fun hm => h2 (image_subset_range _ _ hm))
        fun hm => h1 (image_subset_range _ _ hm)]

end FurtherNotions.IsExchangedGlueing

namespace BordismPresentation.ModularFunctor

variable {S T : ParametrizedSurface} {a b : S.index} {G : ParametrizedSurface.Gluing S a b T}
  {X : SmoothModel S} {Y : SmoothModel T} {C : Type u} [Category.{0} C] [MonoidalCategory C]
  [RightRigidCategory C] {V V' : C} {E : RibbonDiagramB C (.of (V, true)) (.of (V', false))}
  {lS : S.index → C} {l : T.index → C} {W : DecoratedCobordism (X.decorate lS) (Y.decorate l)}

/-- The class of a handle cobordism between its own models. -/
theorem glueClass_self (hW : IsHandle G X Y E W) :
    glueClass X Y hW = Cob.homMk (S := (⟨X.decorate lS⟩ : Cob (cobordismLaws C)))
      (T := ⟨Y.decorate l⟩) W hW.isAdmissible := by
  delta glueClass
  rw [cylinderMor_id, cylinderMor_id]
  exact (Category.id_comp _).trans (Category.comp_id _)

end BordismPresentation.ModularFunctor

namespace FarTopology.ConformalBlocks

open FarTopology.ConformalBlocks.Skein

variable {C : Type 1} [Category.{0} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C]
  {θ : 𝟭 C ≅ 𝟭 C} [Fintype (TensorCat.SimpleClass C)] {r : ℂ}
  {obj : DecoratedSurface C → ModuleCat.{0} ℂ}
  {map : ∀ {S T : DecoratedSurface C}, DecoratedCobordism S T → (obj S ⟶ obj T)}
  {μ : ∀ S T : DecoratedSurface C, obj S ⊗ obj T ≅ obj (S.sum T)}
  {η : 𝟙_ (ModuleCat.{0} ℂ) ≅ obj DecoratedSurface.empty}

/-- **The morphism on the arc read from its other end.**  For every `g` there is an `f` such that a
handle with `f` on its arc and a handle of the exchanged glueing with `g` have one map. -/
theorem exists_exchanged_coupon (hθ : TensorCat.IsModular ℂ θ)
    (hr : r ^ 2 = TensorCat.premodularDim ℂ θ)
    (hZ : ReshetikhinTuraev.IsGraphTQFT ℂ θ r obj map μ η) {a b : C} (g : b ⟶ aᘁ) :
    ∃ f : a ⟶ bᘁ, ∀ {S S' : MarkedSurface} {p q : S.points}
      {c : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
        Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}
      {c' : Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier)) →
        Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier))}
      {G : S.Glueing p q c S'} {G' : S.Glueing q p c' S'} (_ : FurtherNotions.IsExchangedGlueing G G')
      {δ : SurfaceDecoration S} {δ' : SurfaceDecoration S'} {col : S.points → C}
      {col' : S'.points → C} (_ : ∀ y, col (G.keep y) = col' y) (hp : col p = a) (hq : col q = b)
      {M M' : DecoratedCobordism (δ.decorate col univ) (δ'.decorate col' univ)},
      IsHandleCobordism G (eqToHom hp ≫ f ≫ eqToHom (congrArg (fun x => (xᘁ : C)) hq.symm)) M →
      IsHandleCobordism G' (eqToHom hq ≫ g ≫ eqToHom (congrArg (fun x => (xᘁ : C)) hp.symm)) M' →
      map M' = map M := by
  obtain ⟨Th, I, e, hT, hmap, -, -⟩ := exists_graphTheory_of_isGraphTQFT hθ hr hZ
  have hE : RespectsEval θ Th := hT.respectsEval hθ
  obtain ⟨R, Φ, K, -, hR, hK, hKc, hfix, hdet, hfig⟩ := exists_turned hθ.1.2 g
  replace hfig := columnFigure_turned _ R Φ hK hKc hfix hfig
  obtain ⟨f, hf⟩ : ∃ f : a ⟶ bᘁ, RibbonDiagramB.eval θ (turnedExpr g R) = f := ⟨_, rfl⟩
  refine ⟨f, ?_⟩
  intro S S' p q c c' G G' h δ δ' col col' hl hp hq M M' hM hM'
  subst hp hq
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hM hM'
  obtain ⟨W₀, P, Q, j, hj⟩ := exists_isHandleMap G
  obtain ⟨D, D', hD, rfl, rfl, -⟩ := exists_isGlueingFamily G hj.1 isClosed_empty
    fun _ _ _ => notMem_empty _
  have hD' := h.isGlueingFamily hD
  obtain ⟨M₁, W₁, hM₁, hW₁, hsq₁⟩ := hj.exists_isHandleCobordism hD δ δ' col col' hl f
  obtain ⟨M₂, W₂, hM₂, hW₂, hsq₂⟩ := (h.isHandleMap hj).exists_isHandleCobordism hD' δ δ' col col'
    (h.keep_eq ▸ hl) g
  rw [hM.map_eq hZ.1 hM₁, hM'.map_eq hZ.1 hM₂]
  obtain ⟨A, hA⟩ := D.exists_cylinder δ col
  obtain ⟨B, hB⟩ := D'.exists_cylinder δ' col'
  obtain ⟨B', hB'⟩ := D'.exists_cylinder_symm δ' col'
  have hBB := (D'.map_comp_cylinders hZ.1 δ' col' hB hB').1
  suffices map W₂ = map W₁ by
    have h₁ := congrArg (· ≫ map B') (hsq₁ hZ.1 A B hA hB)
    have h₂ := congrArg (· ≫ map B') (hsq₂ hZ.1 A B hA hB)
    simp only [Category.assoc, hBB, Category.comp_id] at h₁ h₂
    rw [h₁, h₂, this]
  have hW : IsHandle hD.gluing D.model D'.model (turnedExpr g R) W₂ :=
    (hW₂.swap Φ hK hKc hfix hdet hfig).congr_gluing (G' := hD.gluing)
      (fun _ hx => (h.gluingMap_eq hD.discs (IsGlueingFamily.notMem_of_body hx)).symm)
      h.keep_eq.symm
  obtain ⟨-, -, -, hw, k, hk, hkfig⟩ := id hW
  obtain ⟨W₃, hψ₃, hW₃⟩ := exists_isHandle hk rfl rfl hl f
  have h13 := (glueClass_self hW₃).symm.trans ((glueClass_eq hW₁ hW₃ hW₁.carriesLagrangians
    hW₃.carriesLagrangians D.model D'.model).trans (glueClass_self hW₁))
  refine ModuleCat.hom_ext (LinearMap.ext fun v => ?_)
  obtain ⟨x, rfl⟩ := (e _).surjective v
  rw [← hmap W₂ hW.isAdmissible, ← hmap W₁ hW₁.isAdmissible, ← h13]
  refine congrArg (e _) ?_
  have hsum := hE.sum_smul_map_eq_zero ![(1 : ℂ), -1] (by simp [RibbonDiagramB.ends])
    (?_ : ∑ i, ![(1 : ℂ), -1] i • RibbonDiagramB.eval θ (![turnedExpr g R,
      RibbonDiagramB.coupon (.of (col p, true)) (.of (col q, false)) f] i) = 0)
    (hk.isCubeFamily (W := ![W₂, W₃]) (Fin.forall_fin_two.2 ⟨⟨Diffeomorph.refl _ _ _,
      CGP.isBordismEquiv_refl _, hw, by
        show BordismFigure.map id W₂.graph.figure = _
        rw [BordismFigure.map_id_eq]
        exact hkfig⟩, hψ₃⟩))
    (Fin.forall_fin_two.2 ⟨hW.isAdmissible, hW₃.isAdmissible⟩) x
  · simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, one_smul, neg_smul,
      ← sub_eq_add_neg, sub_eq_zero] at hsum
    exact hsum
  · rw [Fin.sum_univ_two]
    refine (congrArg₂ (fun u v : col p ⟶ (col q)ᘁ => (1 : ℂ) • u + (-1 : ℂ) • v) hf rfl :).trans ?_
    show (1 : ℂ) • f + (-1 : ℂ) • f = 0
    rw [← add_smul, add_neg_cancel, zero_smul]

end FarTopology.ConformalBlocks

end
